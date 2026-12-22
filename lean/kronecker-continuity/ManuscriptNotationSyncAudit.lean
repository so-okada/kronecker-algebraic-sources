import ManuscriptPDFSync20261026
import KroneckerManuscriptNotationSync

/-! Integration check for the manuscript's concatenation and Section 9 notation.
The main target is checked with only the three standard Lean axioms. -/
#print axioms KroneckerReadableMain.semantic_main
#print axioms KroneckerManuscriptNotationSync.balance_comparison_prefixes
#print axioms KroneckerManuscriptNotationSync.vertical_domain_iff
#print axioms KroneckerNaturalPathGradings.BalList_precursor_independent
#print axioms KroneckerManuscriptNotationSync.adjacent_exchange_mem
#print axioms KroneckerManuscriptNotationSync.WrapExch_nonempty
