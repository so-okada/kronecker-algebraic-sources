import KroneckerAlgebraic

-- Definition 2.36 and Lemmas 2.37, 3.2, 3.10 and 3.15 in the occurrence model.
#print axioms KroneckerAlgebraic.RootDebt.positivePath_iff_partial
#print axioms KroneckerAlgebraic.RootDebt.path_iff
#print axioms KroneckerAlgebraic.RootDebt.balance_bounds
#print axioms KroneckerAlgebraic.RootDebt.count_eq
#print axioms KroneckerAlgebraic.RootDebt.precursor_saturated
#print axioms KroneckerAlgebraic.RootDebt.nodeCutSeqs_of_word
#print axioms KroneckerAlgebraic.NodeCuts.block_cuts_unique

-- Lemma 4.5 and the divided-difference results without a manuscript statement: only standard axioms.
#print axioms KroneckerAlgebraic.map_C_isAlgebraic
#print axioms KroneckerAlgebraic.zeroBalance_isAlgebraic
#print axioms KroneckerAlgebraic.delta_isAlgebraic
#print axioms KroneckerAlgebraic.deltaIter_isAlgebraic

-- Proposition 4.12 for arbitrary nonempty NE paths. The NY theorem is an
-- explicit argument of periodic_path_series_algebraic.
#print axioms KroneckerAlgebraic.cycleShape_path_repetition
#print axioms KroneckerAlgebraic.rDebtCount_closed_path_periods
#print axioms KroneckerAlgebraic.closedCycleSeries_eq_expand_path
#print axioms KroneckerAlgebraic.periodic_path_series_algebraic

-- Lemma 6.20 includes denominator one and the folded boundary m = 4, r = 2.
#print axioms KroneckerAlgebraic.rationalPeriod_one
#print axioms KroneckerAlgebraic.rationalPeriod_eq_RatRunLen
#print axioms KroneckerAlgebraic.periodicGrowth_eq_coprimeSlope
#print axioms KroneckerAlgebraic.periodic_count_limit_fundamental

-- Lemma 6.21, including the integer case.
#print axioms KroneckerAlgebraic.rationalEdgeSeries_radius_fundamental

-- Lemma 6.22 is one assertion; the wrapper includes denominator one.
#print axioms KroneckerAlgebraic.exp_profile_algebraic_rational_run

-- Supplementary analytic comparison for Theorem 1.1.
#print axioms KroneckerAlgebraic.Manuscript.analytic_joint_iff
#print axioms KroneckerAlgebraic.Manuscript.theorem_1_1_analytic

-- Theorem 1.1, Corollary 1.2 and additional Lean results on endpoint limit sets.
#check KroneckerAlgebraic.Manuscript.Fm
#check KroneckerAlgebraic.Manuscript.NormSlope
#check KroneckerAlgebraic.Manuscript.Endpt
#check KroneckerAlgebraic.Manuscript.MinNormSlope
#check KroneckerAlgebraic.Manuscript.MaxNormSlope
#check KroneckerAlgebraic.Manuscript.theorem_1_1
#check KroneckerAlgebraic.Manuscript.corollary_1_2
#print axioms KroneckerAlgebraic.Manuscript.extrema_attained
#print axioms KroneckerAlgebraic.Manuscript.theorem_1_1
#print axioms KroneckerAlgebraic.Manuscript.corollary_1_2
#print axioms KroneckerAlgebraic.Manuscript.proposition_7_1


-- Continuity Theorem 5.12 uses the printed RunSlopeBound (the upstream Lean identifier is Mrun); its conversion needs no literature axiom.
#print axioms KroneckerAlgebraic.noninteger_fundamental_lt_Mrun
#print axioms KroneckerAlgebraic.profile_rational_periodic

-- Continuity Definitions 2.29 and 2.31, Lemmas 2.33 and 2.34, and Proposition 2.35.
-- The last two checks concern the frame grading equivalence and frame count.
#check KroneckerManuscriptCanonicalFrame.inverseResidue_spec
#check KroneckerManuscriptCanonicalFrame.inverseResidue_unique
#check KroneckerManuscriptCanonicalFrame.frameWidth_formula
#check KroneckerManuscriptCanonicalFrame.frameHeight_formula
#check KroneckerManuscriptCanonicalFrame.frame_conditions
#check KroneckerManuscriptCanonicalFrame.frameSlope_formula
#check KroneckerManuscriptCanonicalFrame.frameRun_formula
#check KroneckerManuscriptCanonicalFrame.frame_grading_equiv
#check KroneckerManuscriptCanonicalFrame.frame_count

-- Continuity Proposition 10.10, the explicit approximating sequence and growth value.
#check KroneckerManuscriptInteriorDetails.principal_sequence
#check KroneckerManuscriptGrowthValues.principal_dimension_sequence
#check KroneckerManuscriptGrowthValues.upsilon_joint
#check KroneckerManuscriptGrowthValues.principal_profile_lower

-- Continuity Lemma 10.2, Claim 4(b), the exact integer exponents include j = 0.
#check KroneckerRootCrossRatioOrbit.root_ratio_power
#check KroneckerRootCrossRatioOrbit.slope_formula_manuscript

-- Lemmas 6.13–6.16, at the specified principal slope.
#check KroneckerManuscriptCorollaries.scale_quadratic
#check KroneckerManuscriptCorollaries.profile_principal
#check KroneckerAlgebraic.fundamental_subset_interior
#print axioms KroneckerAlgebraic.principal_range
#print axioms KroneckerAlgebraic.principal_rational
#print axioms KroneckerAlgebraic.principal_discriminant
#print axioms KroneckerAlgebraic.principal_normalized
#print axioms KroneckerAlgebraic.principal_profile
