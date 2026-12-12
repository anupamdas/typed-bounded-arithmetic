# Builds with Rocq 9 (rocq makefile) or Coq >= 8.18 (coq_makefile).
COQMAKEFILE ?= $(if $(shell command -v rocq 2>/dev/null),rocq makefile,coq_makefile)

all: Makefile.coq
	$(MAKE) -f Makefile.coq

Makefile.coq: _CoqProject
	$(COQMAKEFILE) -f _CoqProject -o Makefile.coq

kernel-checker: Makefile.coq
	$(MAKE) -f Makefile.coq theories/KernelChecker.vo

clean:
	if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq cleanall; fi
	rm -f Makefile.coq Makefile.coq.conf .Makefile.coq.d .lia.cache .nia.cache

.PHONY: all clean kernel-checker
