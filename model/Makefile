# Default target
all: Makefile.coq
	+@$(MAKE) -f Makefile.coq all
.PHONY: all

# Forward every other target to the generated makefile.
%: Makefile.coq phony
	+@$(MAKE) -f Makefile.coq $@
phony: ;
.PHONY: phony

clean: Makefile.coq
	+@$(MAKE) -f Makefile.coq clean
	find theories \( -name "*.d" -o -name "*.vo" -o -name "*.vo[sk]" -o -name "*.aux" -o -name "*.cache" -o -name "*.glob" \) -print -delete || true
	rm -f Makefile.coq Makefile.coq.conf .Makefile.coq.d .lia.cache
.PHONY: clean

Makefile.coq: _RocqProject Makefile
	"$(COQBIN)rocq" makefile -f _RocqProject -o Makefile.coq

# These files are sources, not targets to forward.
Makefile _RocqProject luminus-model.opam:: ;
