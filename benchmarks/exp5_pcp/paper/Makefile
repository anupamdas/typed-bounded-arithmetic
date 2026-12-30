MAIN_TEX := main.tex
MAIN_PDF := main.pdf

.PHONY: all pdf clean distclean

all: $(MAIN_PDF)
pdf: $(MAIN_PDF)

$(MAIN_PDF): $(MAIN_TEX) references.bib
	pdflatex -interaction=nonstopmode -halt-on-error $(MAIN_TEX)
	pdflatex -interaction=nonstopmode -halt-on-error $(MAIN_TEX)
	pdflatex -interaction=nonstopmode -halt-on-error $(MAIN_TEX)

clean:
	rm -f *.aux *.log *.out *.toc *.bbl *.blg *.fls *.fdb_latexmk

distclean: clean
	rm -f $(MAIN_PDF)
