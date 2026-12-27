-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Revised for version 2. Earlier material retains its original terms.
module

public import E6Adjoint

-- Foundations: Triangulated SOD & Calculus
#print axioms E6Adjoint.Triangulated.leftMutationObj_mem_rightOrthogonal
#print axioms E6Adjoint.Triangulated.rightMutationObj_mem_leftOrthogonal
#print axioms E6Adjoint.Triangulated.rightMutation_leftMutation_iso
#print axioms E6Adjoint.Triangulated.leftMutation_rightMutation_iso
#print axioms E6Adjoint.Triangulated.inducedPolarizationObj_mem_residualCategory
#print axioms E6Adjoint.Triangulated.ratSingle0_isExceptional
#print axioms E6Adjoint.Triangulated.ratSingle0_isStrongExceptionalCollection
#print axioms E6Adjoint.TriangulatedCalculus.mem_of_retract_of_rightAdmissible
#print axioms E6Adjoint.TriangulatedCalculus.mem_of_hasFiniteFiltration
#print axioms E6Adjoint.TriangulatedCalculus.mem_of_single_missing_piece
#print axioms E6Adjoint.TriangulatedCalculus.isSemiorthogonalSequence_triangulatedSpan
#print axioms E6Adjoint.TriangulatedCalculus.isAutoEquivInvariant_triangulatedSpan
#print axioms E6Adjoint.TriangulatedCalculus.rightMutationObj_iso_of_extVanish_generators
#print axioms E6Adjoint.TriangulatedCalculus.isMinimalLefschetz_of_block_bound
#print axioms E6Adjoint.TriangulatedCalculus.full_of_contains_sub_and_orth_gen

-- Foundations: Glued Vector Bundles & Group-Scheme Homogeneous Bundles
#print axioms E6Adjoint.Bundles.CocycleData.gluedVectorBundle_locallyFree
#print axioms E6Adjoint.Bundles.O_SpecQ_coherent
#print axioms E6Adjoint.Bundles.trivialBundle_SpecQ_rank2_locallyFree
#print axioms E6Adjoint.GroupScheme.AlgebraicRep.eval_convMul
#print axioms E6Adjoint.GroupScheme.PrincipalBundle.assocVectorBundle_locallyFree
#print axioms E6Adjoint.GroupScheme.homogeneousVectorBundle_locallyFree
#print axioms E6Adjoint.GroupScheme.Gm_assocBundle_SpecQ_locallyFree

-- Geometry: E6 Root System, Homogeneous Bundles, Cartan Cubic, F4 Orbit
#print axioms E6Adjoint.Geometry.e6CartanMatrix_isSymm
#print axioms E6Adjoint.Geometry.e6CartanMatrix_det
#print axioms E6Adjoint.Geometry.highestRoot_eq_omega2
#print axioms E6Adjoint.Geometry.e6DiagramSigma_preserves_cartan
#print axioms E6Adjoint.Geometry.lp2Dual_invol
#print axioms E6Adjoint.Geometry.lp2Rank_3omega1
#print axioms E6Adjoint.Geometry.cartanCubicEval_smul
#print axioms E6Adjoint.Geometry.cartanCubic_s0Vec
#print axioms E6Adjoint.Geometry.cartanCubic_sSingVec_rat
#print axioms E6Adjoint.Geometry.cayleySampleVec_gradVanish
#print axioms E6Adjoint.Geometry.polyInvIdeal_isHopfIdeal
#print axioms E6Adjoint.Geometry.vecStabIdeal_isHopfIdeal
#print axioms E6Adjoint.Geometry.sl3TripleAction_preserves_cartanCubic
#print axioms E6Adjoint.Geometry.f4Sample_preserves_cartanCubic
#print axioms E6Adjoint.Geometry.f4Sample_fixes_s0
#print axioms E6Adjoint.Geometry.E6AdjointObjects.S_bundle_locallyFree

-- Derived Category & E6 Quiver
#print axioms E6Adjoint.Derived.e6Bipartite_no_length2_path
#print axioms E6Adjoint.Derived.PathAlgebra.vertexIdem_mul_arrow_mul_vertexIdem
#print axioms E6Adjoint.Derived.e6PathAlgebra_finrank
#print axioms E6Adjoint.Derived.a2PathAlgebra_finrank
#print axioms E6Adjoint.Derived.regularModule_in_DbE6
#print axioms E6Adjoint.Derived.isBoundedFinDim_isTriangulated
#print axioms E6Adjoint.MainStatements.singleObj_isBoundedCoherent

-- Combinatorics: Complete 352 / 352 Appendix A DAG + BBW + Koszul + Geometry Bridge
#print axioms E6Adjoint.Combinatorics.appA_all_352_verified
#print axioms E6Adjoint.Combinatorics.checkAll352_eq_replicate
#print axioms E6Adjoint.Combinatorics.certTable_all_LDom
#print axioms E6Adjoint.Combinatorics.lp2Rank_certTable_eq
#print axioms E6Adjoint.Combinatorics.lemma_3_3_root_witness
#print axioms E6Adjoint.Combinatorics.prop_3_4_irreducible_pairs_proof
#print axioms E6Adjoint.Combinatorics.N66_irreducible_pairs_proof
#print axioms E6Adjoint.Combinatorics.backward_tTilde_pairs_ok
#print axioms E6Adjoint.Combinatorics.prop_4_1_koszul_acyclic_proof

-- Section 3: Lemmas 3.1, 3.2, 3.3, Prop 3.4, Theorem 1.1(1)
#print axioms E6Adjoint.Proofs.Section3.lemma_3_1_vanish
#print axioms E6Adjoint.Proofs.Section3.lemma_3_2_Ttilde_O
#print axioms E6Adjoint.Proofs.Section3.lemma_3_2_O_Ttilde
#print axioms E6Adjoint.Proofs.Section3.lemma_3_2_Ttilde_Ttilde
#print axioms E6Adjoint.Proofs.Section3.lemma_3_2_Ttilde_exceptional
#print axioms E6Adjoint.Proofs.Section3.lemma_3_3_Ttilde_S1
#print axioms E6Adjoint.Proofs.Section3.lemma_3_3_Ttilde_S6
#print axioms E6Adjoint.Proofs.Section3.lemma_3_3_S1_Ttilde
#print axioms E6Adjoint.Proofs.Section3.lemma_3_3_S6_Ttilde
#print axioms E6Adjoint.Proofs.Section3.theorem_1_1_part1
#print axioms E6Adjoint.Proofs.Section3.C1_exceptional_and_pure
#print axioms E6Adjoint.Proofs.Section3.Lmin_and_mutated_exceptional

-- Section 4: 352-Node DAG Induction & Conditional Headline Theorem 1.1(1)-(3)
#print axioms E6Adjoint.Combinatorics.monad_alt_rank_conservation
#print axioms E6Adjoint.Proofs.Section4.dag_352_all_in_T
#print axioms E6Adjoint.Proofs.Section4.theorem_1_1_part2
#print axioms E6Adjoint.Proofs.Section4.theorem_1_1_part3
#print axioms E6Adjoint.Proofs.Section4.theorem_1_1

-- Section 5: Residual Category R = N^perp ~ D^b(E6) & Conditional Headline Theorem 1.2(1)-(3)
#print axioms E6Adjoint.Combinatorics.prop_3_4_all_T3_bbw
#print axioms E6Adjoint.Combinatorics.lemma_5_1_fromGrT
#print axioms E6Adjoint.Combinatorics.prop_5_4_toGrT
#print axioms E6Adjoint.Combinatorics.prop_5_4_euler_sl6_check
#print axioms E6Adjoint.Combinatorics.e6PathAlgebra_aut_inner
#print axioms E6Adjoint.Section5Pinning.end_biproduct_iso_pathAlgebra_E6
#print axioms E6Adjoint.Proofs.Section5.lemma_5_1_direct_residual
#print axioms E6Adjoint.Proofs.Section5.lemma_5_2_tauR_powers
#print axioms E6Adjoint.Proofs.Section5.theorem_1_2_part1
#print axioms E6Adjoint.Proofs.Section5.lemma_5_2_serre_inv_obj
#print axioms E6Adjoint.Proofs.Section5.eq_5_4_C6_full_exceptional
#print axioms E6Adjoint.Proofs.Section5.prop_5_3_ext_table
#print axioms E6Adjoint.Proofs.Section5.prop_5_4_adjacent_ext
#print axioms E6Adjoint.Proofs.Section5.sigmaR_comm_tauR_obj
#print axioms E6Adjoint.Proofs.Section5.theorem_5_5_periodicity
#print axioms E6Adjoint.Proofs.Section5.theorem_1_2

-- Geometry, categorical deductions and concrete examples
#print axioms E6Adjoint.GroupScheme.homogeneousVectorBundleIsoStructureSheaf
#print axioms E6Adjoint.Bundles.isCoherent_of_isLocallyFreeOfRank
#print axioms E6Adjoint.Bundles.isPureVectorBundleOfRank_of_distTriang
#print axioms E6Adjoint.Proofs.Section3.contact_triangles
#print axioms E6Adjoint.Proofs.Section3.contact_purity
#print axioms E6Adjoint.Proofs.Section3.sigma_fixed_extension
#print axioms E6Adjoint.AdjointMonad.balance
#print axioms E6Adjoint.Proofs.Section3.monad_M2_triangles
#print axioms E6Adjoint.Derived.ComplexFiltration.hasFiniteFiltration
#print axioms E6Adjoint.ExteriorComplex.Model.forward
#print axioms E6Adjoint.ExteriorComplex.Model.oneMissing
#print axioms E6Adjoint.Combinatorics.critical_tensor_acyclic
#print axioms E6Adjoint.Proofs.Section3.lemma_3_3_nonlifting
#print axioms E6Adjoint.Geometry.connected_of_global_sections
#print axioms E6Adjoint.Proofs.Section4.slice_orbit_iso
#print axioms E6Adjoint.KoszulTransfer.Inputs.mem
#print axioms E6Adjoint.CayleyTransfer.cayleyPostnikov
#print axioms E6Adjoint.TriangulatedCalculus.HasGradedLayers.mem_middle
#print axioms E6Adjoint.Proofs.Section4.CodimensionOne.rotate_prefix
#print axioms E6Adjoint.Proofs.Section4.CodimensionOne.deletion
#print axioms E6Adjoint.TriangulatedCalculus.exists_evaluation_triangle
#print axioms E6Adjoint.Derived.EulerFiber.action_one
#print axioms E6Adjoint.Derived.EulerFiber.SectionData.composition_surjective
#print axioms E6Adjoint.Geometry.field_orbit
#print axioms E6Adjoint.Geometry.orbit_isIso
#print axioms E6Adjoint.Pinning.regularSection_nonempty
#print axioms E6Adjoint.Pinning.bundleCoherence
#print axioms E6Adjoint.Pinning.PrintedInputsThm11.bbw_irr_exceptional
#print axioms E6Adjoint.GroupScheme.GmWeightZeroIsoSpecQ
#print axioms E6Adjoint.Bundles.trivialBundle_SpecQ_rank2_coherent
#print axioms E6Adjoint.Bundles.trivialBundle_SpecQ_rank2_nontrivial
#print axioms E6Adjoint.Bundles.isLocallyFreeOfRank_of_shortExact
#print axioms E6Adjoint.Contact.Extension.of_shortExact
#print axioms E6Adjoint.Contact.boundary_bijective
#print axioms E6Adjoint.TriangulatedCalculus.contactRigidity
#print axioms E6Adjoint.TriangulatedCalculus.HasFiniteFiltration.reflectExact
#print axioms E6Adjoint.AdjointMonad.two_sequences
#print axioms E6Adjoint.Combinatorics.self_profile
#print axioms E6Adjoint.Combinatorics.adjSummand
#print axioms E6Adjoint.CayleyTransfer.relBBW_total
#print axioms E6Adjoint.CayleyTransfer.checkedRow
#print axioms E6Adjoint.SliceResolution.Resolved.filtration
#print axioms E6Adjoint.SliceResolution.Resolved.sections
#print axioms E6Adjoint.Proofs.Section4.slice_sections
#print axioms E6Adjoint.Proofs.Section4.closed_point_spanning
#print axioms E6Adjoint.Derived.EulerFiber.action_injective
#print axioms E6Adjoint.Derived.EulerFiber.Data.surjective
#print axioms E6Adjoint.Derived.EulerFiber.cubic_sanity
#print axioms E6Adjoint.Derived.EulerFiber.Sanity.global_sanity
#print axioms E6Adjoint.Derived.EulerFiber.evaluation_and_composition
#print axioms E6Adjoint.Derived.ComplexFiltration.hasFiniteFiltration_threeTerm
#print axioms E6Adjoint.Combinatorics.prop_3_4_pos_def_proof
#print axioms E6Adjoint.Combinatorics.prop_4_1_targets_proof
#print axioms E6Adjoint.Combinatorics.prop_5_4_bbw_proof
