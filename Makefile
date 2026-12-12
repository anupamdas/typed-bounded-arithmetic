PAPER_DIR := paper
ROCQ_DIR := rocq
PROVER_DIR := prover
MAIN_TEX := $(PAPER_DIR)/main.tex
MAIN_PDF := $(PAPER_DIR)/main.pdf

.PHONY: all paper rocq rocq-kernel prover test-prover web clean distclean

all: paper rocq prover

paper: $(MAIN_PDF)

rocq:
	$(MAKE) -C $(ROCQ_DIR)

rocq-kernel:
	$(MAKE) -C $(ROCQ_DIR) kernel-checker

prover:
	cargo build --manifest-path $(PROVER_DIR)/Cargo.toml

web:
	./web/build.sh

test-prover:
	$(MAKE) rocq-kernel
	cargo test --manifest-path $(PROVER_DIR)/Cargo.toml

$(MAIN_PDF): $(MAIN_TEX) $(PAPER_DIR)/references.bib
	@if command -v latexmk >/dev/null 2>&1; then \
		latexmk -pdf -cd -interaction=nonstopmode -halt-on-error $(MAIN_TEX); \
	else \
		cd $(PAPER_DIR) && \
		pdflatex -interaction=nonstopmode -halt-on-error main.tex && \
		pdflatex -interaction=nonstopmode -halt-on-error main.tex && \
		pdflatex -interaction=nonstopmode -halt-on-error main.tex; \
	fi

clean:
	@if command -v latexmk >/dev/null 2>&1; then \
		latexmk -c -cd $(MAIN_TEX); \
	else \
		rm -f $(PAPER_DIR)/*.aux $(PAPER_DIR)/*.bbl $(PAPER_DIR)/*.blg \
		      $(PAPER_DIR)/*.log $(PAPER_DIR)/*.out $(PAPER_DIR)/*.toc; \
	fi

distclean:
	@if command -v latexmk >/dev/null 2>&1; then \
		latexmk -C -cd $(MAIN_TEX); \
	else \
		$(MAKE) clean && rm -f $(MAIN_PDF); \
	fi
	$(MAKE) -C $(ROCQ_DIR) clean
	cargo clean --manifest-path $(PROVER_DIR)/Cargo.toml
	cargo clean --manifest-path web/wasm/Cargo.toml
	rm -rf web/dist
