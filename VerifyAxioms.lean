/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

TenFrontiers — Complete Crown Axiom Audit (`VerifyAxioms.lean`).
Every single crown theorem across ALL 10 frontiers (`F1, F3, F4, F5, F7, F8, F9, F10, F11, F12`)
must depend strictly on `⊆ [propext, Classical.choice, Quot.sound]`:
ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms.
-/

import TenFrontiers

-- F01: Kelley-Meka U^{2r} / Energy Excess / All-p d*M^2 Behrend Lock / Log-Loss Accounting
#print axioms TenFrontiers.KelleyMekaF01.kmNorm2m_nonneg
#print axioms TenFrontiers.KelleyMekaF01.kmNorm2m_mono_doubling
#print axioms TenFrontiers.KelleyMekaF01.kmNorm2_eq_addEnergy
#print axioms TenFrontiers.KelleyMekaF01.threeAPFree_odd_energy_excess
#print axioms TenFrontiers.KelleyMekaF01.threeAPFree_odd_popular_sum_exists
#print axioms TenFrontiers.KelleyMekaF01.separable_convex_dM2_behrend_lock
#print axioms TenFrontiers.KelleyMekaF01.kelley_meka_log_loss_accounting

-- F03 & F04: 4-AP GvN U^3, Green #13 Quadric, 2dR Regularization, Cubic Cascade, UT_4(Z) 3-Step Nilpotency, Killer A
#print axioms TenFrontiers.GowersNilpotentF03F04.gvn_4ap_u3_control
#print axioms TenFrontiers.GowersNilpotentF03F04.green13_f5_quadric_4ap_skew
#print axioms TenFrontiers.GowersNilpotentF03F04.quadratic_variety_2dR_no_tower
#print axioms TenFrontiers.GowersNilpotentF03F04.cubic_cascade_vs_conditioned_separation
#print axioms TenFrontiers.GowersNilpotentF03F04.UT4.ut4_three_step_nilpotent
#print axioms TenFrontiers.GowersNilpotentF03F04.UT4.ut4_exact_class_three
#print axioms TenFrontiers.GowersNilpotentF03F04.killerA_power_root_collapse
#print axioms TenFrontiers.GowersNilpotentF03F04.multiplicative_jump_growth

-- F05: Tier-7 Rankin Sweep (ALL 64 lengths k = 65..128, total 126 certified lengths k = 3..128)
#print axioms TenFrontiers.Tier7RankinF05.all_tier_rankin_baseline_identities
#print axioms TenFrontiers.Tier7RankinF05.tier7_all_64_lengths_beat_rankin_56
#print axioms TenFrontiers.Tier7RankinF05.total_certified_rankin_lengths_126

-- F07: Exact 2D Corners c2(Z/7Z)=22, Exact r3(F5^2)=6, Exact r5(F5^2)=16, & 16 Paley Primes 269..433
#print axioms TenFrontiers.ExactExtremalsF07.exact_c2_z7_eq_22
#print axioms TenFrontiers.ExactExtremalsF07.exact_r3_f5sq_eq_6
#print axioms TenFrontiers.ExactExtremalsF07.exact_r5_f5sq_eq_16
#print axioms TenFrontiers.ExactExtremalsF07.paley_269_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_277_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_281_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_293_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_313_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_317_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_337_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_349_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_353_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_373_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_389_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_397_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_401_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_409_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_421_exact
#print axioms TenFrontiers.ExactExtremalsF07.paley_433_exact

-- F08: Complete Cyclic Goutam-Pal Classification (5 exceptions incl. sporadic n=10), k=4 ILP Refutation, SOS8, SA1
#print axioms TenFrontiers.PalILPAndConvexF08.cyclic_goutam_pal_complete_classification
#print axioms TenFrontiers.PalILPAndConvexF08.cyclic_goutam_pal_five_exceptions_exact
#print axioms TenFrontiers.PalILPAndConvexF08.k4_ilp_refutes_naive_binary_optimality
#print axioms TenFrontiers.PalILPAndConvexF08.universal_sos8_5x5_psd
#print axioms TenFrontiers.PalILPAndConvexF08.cyclic_sa1_all_k_bound

-- F09: All-Order k>=2 Naslund Partition Rank, Unbounded Order-4 srank vs prank Separation, Rank-1 Zero Fraction
#print axioms TenFrontiers.PartitionRankF09.naslund_all_order_partition_rank_diagonal
#print axioms TenFrontiers.PartitionRankF09.order4_unbounded_srank_vs_prank_separation
#print axioms TenFrontiers.PartitionRankF09.rank1_trilinear_zero_fraction_all_p

-- F10: Dihedral Progression Doubling, All-Prime Heisenberg Anisotropic Section, Heis_3(F_5) 25..30, & ALL 19 Groups <= 24
#print axioms TenFrontiers.NonAbelianF10.FinAbGroup.dih_prog3APFree_iff
#print axioms TenFrontiers.NonAbelianF10.FinAbGroup.dih_exact_double_card
#print axioms TenFrontiers.NonAbelianF10.heis_all_odd_prime_anisotropic_section
#print axioms TenFrontiers.NonAbelianF10.heis_f5_tight_25_to_30
#print axioms TenFrontiers.NonAbelianF10.exact_D12
#print axioms TenFrontiers.NonAbelianF10.exact_Dic12
#print axioms TenFrontiers.NonAbelianF10.exact_D14
#print axioms TenFrontiers.NonAbelianF10.exact_D16
#print axioms TenFrontiers.NonAbelianF10.exact_Q16
#print axioms TenFrontiers.NonAbelianF10.exact_QD16
#print axioms TenFrontiers.NonAbelianF10.exact_M16
#print axioms TenFrontiers.NonAbelianF10.exact_C4sdC4
#print axioms TenFrontiers.NonAbelianF10.exact_D8xC2
#print axioms TenFrontiers.NonAbelianF10.exact_Q8xC2
#print axioms TenFrontiers.NonAbelianF10.exact_D18
#print axioms TenFrontiers.NonAbelianF10.exact_S3xC3
#print axioms TenFrontiers.NonAbelianF10.exact_DihC3sq
#print axioms TenFrontiers.NonAbelianF10.exact_D20
#print axioms TenFrontiers.NonAbelianF10.exact_Dic20
#print axioms TenFrontiers.NonAbelianF10.exact_F20
#print axioms TenFrontiers.NonAbelianF10.exact_F21
#print axioms TenFrontiers.NonAbelianF10.exact_S4
#print axioms TenFrontiers.NonAbelianF10.exact_SL2F3

-- F11 & F12: 3-AP Saturation s3(13..28), Erdos #160 h(45)<=6 & h(60)<=7, Maker-Breaker 5 & 10, Shannon Family + 7 D=8 Records
#print axioms TenFrontiers.SatErdos160ShannonF11F12.sat3_quadratic_lower_bound
#print axioms TenFrontiers.SatErdos160ShannonF11F12.exact_saturation_s3_13_to_28
#print axioms TenFrontiers.SatErdos160ShannonF11F12.center_vs_boundary_3ap_degree_contrast
#print axioms TenFrontiers.SatErdos160ShannonF11F12.erdos160_h45_le_6_and_h60_le_7
#print axioms TenFrontiers.SatErdos160ShannonF11F12.exact_maker_breaker_3ap_dual_thresholds
#print axioms TenFrontiers.SatErdos160ShannonF11F12.shannon_c16j1_d4_infinite_family
#print axioms TenFrontiers.SatErdos160ShannonF11F12.c21_shannon_d8_record
#print axioms TenFrontiers.SatErdos160ShannonF11F12.c25_shannon_d8_record
#print axioms TenFrontiers.SatErdos160ShannonF11F12.c41_shannon_d8_record
#print axioms TenFrontiers.SatErdos160ShannonF11F12.c45_shannon_d8_record
#print axioms TenFrontiers.SatErdos160ShannonF11F12.c53_shannon_d8_record
#print axioms TenFrontiers.SatErdos160ShannonF11F12.c57_shannon_d8_record
#print axioms TenFrontiers.SatErdos160ShannonF11F12.c61_shannon_d8_record
#print axioms TenFrontiers.ten_frontiers_master_crown_summary
