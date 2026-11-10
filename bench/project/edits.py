"""Edits a real session makes to the bourse project, one function at a time.

apply(name, root) applies the edit `name` to a copy of the project under
`root` (the directory that holds `bourse/` and `vendor/tessera/`). Each edit
leaves the project checking with no error. EDITS lists them in order.

usage: python3 -I edits.py [NAME...]
verifies each edit (all of them by default) on a fresh copy of the project:
copies it, applies the edit, and checks the whole project with LUS_CACHE=off.
LUS is the compiler, by default the release build of the compiler in this repository.
"""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
STD = os.path.normpath(os.path.join(HERE, '..', '..', 'std'))


def _path(root, rel):
    return os.path.join(root, rel)


def _replace(root, rel, old, new, count=1):
    p = _path(root, rel)
    with open(p) as f:
        text = f.read()
    found = text.count(old)
    assert found == count, f'{rel}: expected {count} of {old[:60]!r}, found {found}'
    with open(p, 'w') as f:
        f.write(text.replace(old, new))


def _insert_after(root, rel, anchor, new):
    _replace(root, rel, anchor, anchor + new)


def _write(root, rel, text):
    p = _path(root, rel)
    assert not os.path.exists(p), f'{rel} exists already'
    with open(p, 'w') as f:
        f.write(text)


# ---- 1. The body of a leaf function in an entry module ---------------------

def leaf_body_entry(root):
    # The fees first, then one line for the health of the members.
    _replace(root, 'bourse/bin/report.lus', '''    match summary.tally.liquidated == 0 {
        .Yes { }
        .No { puts(text = "clearing: members to close out"); }
    };
    match summary.tally.called == 0 {
        .Yes { puts(text = "clearing: no margin call"); }
        .No { puts(text = "clearing: margin calls made"); }
    };
    match summary.venue_cash == 0 {
        .Yes { puts(text = "clearing: the venue took no fee"); }
        .No { puts(text = "clearing: fees booked to the venue"); }
    };
};''', '''    match summary.venue_cash == 0 {
        .Yes { puts(text = "clearing: no fee booked"); }
        .No { puts(text = "clearing: fees booked to the venue"); }
    };
    match summary.tally.called == 0 {
        .Yes {
            match summary.tally.liquidated == 0 {
                .Yes { puts(text = "clearing: every member is healthy"); }
                .No { puts(text = "clearing: members to close out"); }
            };
        }
        .No { puts(text = "clearing: margin calls made"); }
    };
};''')


# ---- 2. The body of a widely called utility, its type kept -----------------

def util_body(root):
    # The number is compared as the u32 the wire gives, before any widening.
    _replace(root, 'bourse/core/ids.lus', '''public check_account = function (number: u32) -> Option(Account) {
    (to = wide) = convert(x = number, sign = .Unsigned, width = .Bits64);
    .Yes = wide < max_accounts else { .No { .None } };
    .Some(value = .Account(number))
};''', '''public check_account = function (number: u32) -> Option(Account) {
    table: u32 = 4096;
    .Yes = number < table else { .No { .None } };
    .Some(value = .Account(number))
};''')


# ---- 3. A new function in a mid-layer module -------------------------------

def add_function_mid(root):
    _insert_after(root, 'bourse/domain/level.lus', '''    .Ok(value = .Rung(price, qty = total - qty, orders = orders - 1))
};
''', '''
// Two rungs at one price as one level: what a book shows where it merges the
// levels of two feeds. Refused where the prices differ, and where the sum
// would pass a bound of a level.
public merge = function (a: Rung, b: Rung) -> Result(Rung, Fault) {
    .Yes = a.price == b.price else { .No { .Error(reason = .Crossed) } };
    .No = max_total - a.qty < b.qty else { .Yes { .Error(reason = .Overflow) } };
    .No = max_orders - a.orders < b.orders else { .Yes { .Error(reason = .BookFull) } };
    .Ok(value = .Rung(price = a.price, qty = a.qty + b.qty, orders = a.orders + b.orders))
};
''')


# ---- 4. A field added to a shared type, and its users fixed ----------------

def add_field_shared(root):
    # Orders of one group never trade with each other. A new order is in the
    # group of its account; every function that takes an order apart and
    # builds it again carries the group across.
    _replace(root, 'bourse/core/types.lus', '''        filled: u64,
        stamp: u64,
''', '''        filled: u64,
        stamp: u64,
        // The self-trade group: orders of one group never trade together.
        group: u32,
''')
    _replace(root, 'bourse/core/types.lus', 'filled = 0, stamp))', 'filled = 0, stamp, group = account))')
    _replace(root, 'bourse/core/types.lus', 'qty, filled, stamp) = order;', 'qty, filled, stamp, group) = order;')
    _replace(root, 'bourse/core/types.lus', 'filled = filled + amount, stamp))', 'filled = filled + amount, stamp, group))')
    o = 'bourse/domain/order.lus'
    _replace(root, o, 'price, qty, filled, stamp) = order;', 'price, qty, filled, stamp, group) = order;', count=3)
    _replace(root, o, 'filled = filled + amount, stamp))', 'filled = filled + amount, stamp, group))')
    _replace(root, o, 'qty = old, filled, stamp) = order;', 'qty = old, filled, stamp, group) = order;')
    _replace(root, o, 'qty, filled, stamp), removed', 'qty, filled, stamp, group), removed')
    _replace(root, o, 'qty = qty - taken, filled, stamp), cut', 'qty = qty - taken, filled, stamp, group), cut')
    _replace(root, o, 'qty = filled, filled, stamp);', 'qty = filled, filled, stamp, group);')
    _replace(root, o, '.Order(id, account, side, kind, filled) = order;', '.Order(id, account, side, kind, filled, group) = order;')
    _replace(root, o, 'price = priced.value, qty, filled, stamp))', 'price = priced.value, qty, filled, stamp, group))')
    _replace(root, 'bourse/util/validate.lus', 'filled = 0, stamp))', 'filled = 0, stamp, group = owner.number))')
    _replace(root, 'bourse/util/codec.lus', 'filled = c, stamp = d))', 'filled = c, stamp = d, group = key.id))')
    _replace(root, 'bourse/service/engine.lus', '''    .Order(account, side, kind, price, qty, filled, stamp) = order;
    .Order(id, account, side, kind, price, qty, filled, stamp)''', '''    .Order(account, side, kind, price, qty, filled, stamp, group) = order;
    .Order(id, account, side, kind, price, qty, filled, stamp, group)''')


# ---- 5. The type of a widely called function changed, callers fixed --------

def change_type_callers(root):
    # `check_price` and `check_qty` of the limits say why they refuse, as a
    # Result, so a caller can pass the fault on. Every caller tests `.Ok`.
    _replace(root, 'bourse/core/limits.lus', '''public Bounded = type (limit: Natural) {''', '''(Fault) = bourse.core.fault;

public Bounded = type (limit: Natural) {''')
    _replace(root, 'bourse/core/limits.lus', '''public check_price = function (price: u64) -> Option(Bounded(1000000000)) {
    .No = max_price < price else { .Yes { .None } };
    .Some(value = .Bounded(value = price))
};

public check_qty = function (qty: u64) -> Option(Bounded(1000000000)) {
    .No = max_qty < qty else { .Yes { .None } };
    .No = qty == 0 else { .Yes { .None } };
    .Some(value = .Bounded(value = qty))
};''', '''public check_price = function (price: u64) -> Result(Bounded(1000000000), Fault) {
    .No = max_price < price else { .Yes { .Error(reason = .BadPrice) } };
    .Ok(value = .Bounded(value = price))
};

public check_qty = function (qty: u64) -> Result(Bounded(1000000000), Fault) {
    .No = max_qty < qty else { .Yes { .Error(reason = .BadQty) } };
    .No = qty == 0 else { .Yes { .Error(reason = .BadQty) } };
    .Ok(value = .Bounded(value = qty))
};''')
    callers = {'bourse/bin/audit.lus': 1, 'bourse/bin/report.lus': 2, 'bourse/util/text.lus': 2,
               'bourse/util/codec.lus': 4}
    for rel, count in callers.items():
        p = _path(root, rel)
        with open(p) as f:
            lines = f.read().split('\n')
        fixed = 0
        for i, line in enumerate(lines):
            if ('check_price(price' in line or 'check_qty(qty' in line) and '.Some(value =' in line:
                assert 'else { .None {' in line, (rel, line)
                lines[i] = line.replace('.Some(value =', '.Ok(value =').replace('else { .None {', 'else { .Error {')
                fixed += 1
        assert fixed == count, (rel, fixed)
        with open(p, 'w') as f:
            f.write('\n'.join(lines))


# ---- 6. A parameter of a widely used lemma renamed, callers positional -----

def rename_param(root):
    _replace(root, 'bourse/core/limits.lus', '''public notional_le = function (price: u64, qty: u64, price_ok: natural(price) <= 1000000000, qty_ok: natural(qty) <= 1000000000)
    -> natural(price) * natural(qty) <= 1000000000000000000 {
    by_price = natural_product_keeps_less_or_equal(_, _, natural(qty), price_ok);''', '''public notional_le = function (price: u64, lots: u64, price_ok: natural(price) <= 1000000000, lots_ok: natural(lots) <= 1000000000)
    -> natural(price) * natural(lots) <= 1000000000000000000 {
    by_price = natural_product_keeps_less_or_equal(_, _, natural(lots), price_ok);''')


# ---- 7. A proof inside a domain function, written another way -------------

def rewrite_proof(root):
    # The costs come from `money.notional`, whose `same` names the products as
    # price times lots: bound those atoms directly, with no turn of a product.
    _replace(root, 'bourse/domain/position.lus', '''    old_le = lemmas.mul_le_right(natural(held), entry_ok);
    new_le = lemmas.mul_le_right(natural(added), price_ok);
    turn_old = natural_product_is_commutative(natural(entry), natural(held));
    turn_new = natural_product_is_commutative(natural(price), natural(added));
''', '''    old_le = natural_product_keeps_less_or_equal(_, _, natural(held), entry_ok);
    new_le = natural_product_keeps_less_or_equal(_, _, natural(added), price_ok);
''')


# ---- 8. A function body in the third-party library -------------------------

def library_body(root):
    _replace(root, 'vendor/tessera/num/bounds.lus', '''    room = top_u64 - b;
    match room < a {
        .Yes { (sum = top_u64) }
        .No { (sum = a + b) }
    }
};''', '''    match checked_sum(a, b) {
        .Ok(value = (sum = exact)) { (sum = exact) }
        .Error(reason = over) {
            miss: Not(natural(a) + natural(b) < power_of_two(64)) = over;
            (sum = top_u64)
        }
    }
};''')


# ---- 9. A new module that imports several others ---------------------------

SURVEILLANCE = """// bourse/service/surveillance.lus
// Market surveillance over the fills of a session: trades of an account with
// itself, trades far from the reference price, and trades whose notional
// passes a reporting threshold. Each finding is counted, and what was found
// is said through the host.

(Event, Host, puts) = std.effects;
(Pointer, Access) = std.memory;
vec = std.array_list;
(ArrayList) = std.array_list;
(Fill, Flag, fill_notional) = bourse.core.types;
rates = bourse.util.rates;
(Bps) = bourse.util.rates;
log = bourse.util.log;
(saturating_add) = tessera.num.bounds;

public Findings = type {
    public Findings(self_trades: u64, far: u64, large: u64, checked: u64),
};

public nothing_found: Findings = .Findings(self_trades = 0, far = 0, large = 0, checked = 0);

// How far from the reference a trade may print, and the notional above which
// a trade is reported.
public Rules = type {
    public Rules(band: Bps, threshold: u64),
};

// One fill against the rules.
public inspect = function (findings: Findings, fill: Fill, reference: u64, rules: Rules) -> Findings {
    .Findings(self_trades, far, large, checked) = findings;
    own: u64 = match fill.maker_account == fill.taker_account {
        .Yes { 1 }
        .No { 0 }
    };
    moved = rates.move_bps(reference, price = fill.price);
    away: u64 = match rules.band.value < moved.value {
        .Yes { 1 }
        .No { 0 }
    };
    (value) = fill_notional(fill);
    big: u64 = match rules.threshold < value {
        .Yes { 1 }
        .No { 0 }
    };
    .Findings(
        self_trades = saturating_add(a = self_trades, b = own).sum,
        far = saturating_add(a = far, b = away).sum,
        large = saturating_add(a = large, b = big).sum,
        checked = saturating_add(a = checked, b = 1).sum,
    )
};

// Every fill of a session, in the order they traded.
public scan = function (fills: Pointer(ArrayList(T = Fill)), held: ghost ArrayList(T = Fill) = _, read: Access(fills, held) = _, reference: u64, rules: Rules)
    -> (findings: Findings, read) {
    (count) = vec.size(vector = fills);
    found: Findings = loop (i: u64 = 0, acc: Findings = nothing_found) {
        .Yes = i < count else { .No { acc } };
        (got = fill) = vec.get(vector = fills, index = i);
        self(i = i + 1, acc = inspect(findings = acc, fill, reference, rules))
    };
    (findings = found)
};

public clean = function (findings: Findings) -> Flag {
    .Yes = findings.self_trades == 0 else { .No { .Off } };
    .Yes = findings.far == 0 else { .No { .Off } };
    .Yes = findings.large == 0 else { .No { .Off } };
    .On
};

public say = function (done: List(Event) = _, host: Host(done) = _, findings: Findings) -> (host: Host(append(_, done)) = _) {
    match clean(findings) {
        .On { puts(text = "surveillance: nothing to report"); }
        .Off {
            log.say_level(level = .Warn);
            match findings.self_trades == 0 {
                .Yes { }
                .No { puts(text = "surveillance: an account traded with itself"); }
            };
            match findings.far == 0 {
                .Yes { }
                .No { puts(text = "surveillance: trades far from the reference"); }
            };
            match findings.large == 0 {
                .Yes { }
                .No { puts(text = "surveillance: trades above the threshold"); }
            };
        }
    };
};
"""


def new_module(root):
    _write(root, 'bourse/service/surveillance.lus', SURVEILLANCE)


EDITS = [
    'leaf_body_entry',
    'util_body',
    'add_function_mid',
    'add_field_shared',
    'change_type_callers',
    'rename_param',
    'rewrite_proof',
    'library_body',
    'new_module',
]

_FUNCTIONS = {name: globals()[name] for name in EDITS}


def apply(name, root):
    _FUNCTIONS[name](root)


def check(root, lus):
    cmd = [lus, 'check', '--root', f'std={STD}', '--root', f'tessera={root}/vendor/tessera',
           '--root', f'bourse={root}/bourse', f'{root}/vendor/tessera', f'{root}/bourse']
    env = dict(os.environ, LUS_CACHE='off')
    return subprocess.run(cmd, capture_output=True, text=True, env=env)


def verify(names, lus):
    failed = 0
    for name in names:
        with tempfile.TemporaryDirectory() as work:
            root = os.path.join(work, 'project')
            os.makedirs(root)
            for part in ('bourse', 'vendor'):
                shutil.copytree(os.path.join(HERE, part), os.path.join(root, part))
            apply(name, root)
            done = check(root, lus)
            status = 'ok' if done.returncode == 0 else 'FAILED'
            print(f'{name:22} {status}', flush=True)
            if done.returncode != 0:
                failed += 1
                print(done.stdout + done.stderr)
    return failed


if __name__ == '__main__':
    lus = os.environ.get('LUS', os.path.normpath(os.path.join(HERE, '..', '..', 'compiler', 'target', 'release', 'lus')))
    sys.exit(1 if verify(sys.argv[1:] or EDITS, lus) else 0)
