# `erdos-142-ten-frontiers-sweep` — Ten-Frontier Zero-Mathlib Lean 4.36.0 Battlespace Formalization (`F1, F3, F4, F5, F7, F8, F9, F10, F11, F12`)

**Author:** Alexander Stephen Donahue (`0thernes`) · **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)  
**Affiliation:** Independent Researcher, Spokane, WA, USA · **Contact:** `0_0@0thernes.art` · [`https://0thernes.art`](https://0thernes.art)  
**License:** Code & Lean sources `Apache-2.0`; White Paper & documentation `CC-BY-4.0`  
**Toolchain:** Zero-Mathlib Lean `4.36.0` (`autoImplicit = false`, `warningAsError = true`, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms)  
**White Paper:** [`dist/Donahue_2026_erdos142_ten_frontiers_sweep.pdf`](dist/Donahue_2026_erdos142_ten_frontiers_sweep.pdf) (`paper/main.tex`)

> **Honest Epistemic Boundary & Review Status:** **Erdős Problem #142 remains OPEN.** Nothing in this repository proves or disproves $r_k(N) = o(N/\log N)$ for any $k \ge 3$ or solves the Erdős–Turán divergence conjecture. This repository is **not peer reviewed**; every claim is a strictly scoped, machine-checked theorem in zero-Mathlib Lean 4.36.0 backed by `lake env leanchecker --fresh` and an independent zero-float, zero-`ast.Div` Python oracle. See [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), and [`LIMITATIONS.md`](LIMITATIONS.md).

---

## Executive Summary: All 10 Targeted Frontiers Verified Pure-Kernel

| Frontier | Module (`TenFrontiers/*.lean`) | Headline Machine-Checked Results | Epistemic Class |
| :--- | :--- | :--- | :--- |
| **$F_1$** | `KelleyMekaU2rAndBehrendLockF01.lean` | All-odd-$N$ $3$-AP-free additive energy excess $(NM-M^3)^2 \le M(N^2 E(A) - NM^4)$, popular sum translate, **all-$p \ge 2$ separable-convexity $dM^2$ Behrend curvature lock**, and exact Kelley–Meka log-loss exponent law $\theta_3 = 1/(a+b)$. | Universal algebraic / barrier |
| **$F_3, F_4$** | `GowersU3U4NilpotentAndRegF03F04.lean` | Pure-integer $4$-AP Generalized von Neumann $U^3$ control ($\gcd(N,6)=1$), exact Green #13 anisotropic quadric skew on $\mathbb{F}_5^2$ ($|A|=7, T_4(A)=7$), $\le 2dR$ tower-free quadratic regularization, cubic cascade separation, exact $3$-step nilpotency of $\mathrm{UT}_4(\mathbb{Z})$, and Killer-A power-root collapse. | Universal algebraic / exact finite |
| **$F_5$** | `RatLog.lean`, `Tier7RankinSweepF05.lean` | Zero-float exact-rational `atanh` envelope sweep across **all 64 Tier-7 lengths $k \in [65, 128]$** beating classic Rankin $C_{\mathrm{Rankin}}(7)=56$: $C_k < 29.603 < 56$ ($-47.14\%$) and $C_{128} < 26.812 < 56$ ($-52.12\%$). Extends certified horizon (with Campaign v65's 62 lengths $k=3..64$) to **126 consecutive lengths $k=3..128$**. | Exact rational certificate |
| **$F_7$** | `PaleyCoreF07.lean`, `PaleyPrimes269to353F07.lean`, `PaleyPrimes373to433F07.lean`, `CornersZ7AndAffineF5F07.lean` | **Exact $2\mathrm{D}$ corners $c_2(\mathbb{Z}/7\mathbb{Z}) = 22$**, **exact affine-plane extremals $r_3(\mathbb{F}_5^2) = 6$ & Jamison–Brouwer–Schrijver $r_5(\mathbb{F}_5^2) = 16$**, and **16 consecutive Paley–Sárközy exact closures $269 \le p \le 433$** ($\alpha(P_{433}) = 11$) via a proved-sound depth-9 `BoolTree` greedy-peeling clique refuter. | Exact finite universal determinations |
| **$F_8$** | `CyclicAndK4PalILPAndConvexF08.lean` | **Complete classification of cyclic $3$-AP ILP strict binary optimality**: all $n \ge 3$ **iff** $n \notin \{3,4,5,6,10\}$ (discovering the sporadic $n=10$ anomaly $(2,0,0,0,0,2,0,0,0,0)$), **$k=4$ non-binary refutations** at $n \in \{11,12\}$ ($9 > 8 = r_4(n)$), universal $5 \times 5$ degree-8 SOS PSD matrix, and level-1 Sherali–Adams cyclic bound. | Infinite classification & refutations |
| **$F_9$** | `PartitionRankAndOrder4F09.lean` | **First zero-Mathlib proof of Naslund's all-order ($k \ge 2$) partition-rank diagonal theorem** ($|A| \le \mathrm{prank}_k(T)$) via scratch $\mathbb{F}_p$ Gaussian elimination, **unbounded order-4 separation** $\mathrm{prank}_4(T_m)=1$ vs $\mathrm{srank}_4(T_m) \ge m$, and all-$p$ trilinear zero-fraction identity. | Universal algebraic |
| **$F_{10}$** | `NonAbelianGroupsAndHeisF10.lean` | **Unconditional dihedral doubling** $r_3^{\mathrm{prog}}(\mathrm{Dih}(A)) = 2\,r_3(A)$, **all-odd-prime Heisenberg anisotropic section** $r_3^{\mathrm{prog}}(\mathrm{Heis}_3(\mathbb{F}_p)) \ge p^2$, tight **$25 \le r_3^{\mathrm{prog}}(\mathrm{Heis}_3(\mathbb{F}_5)) \le 30$** ($40\%$ cut vs Campaign v65's $\le 50$), and **exact $(r_3^{\mathrm{prog}}, r_3^{\mathrm{eq}})$ atlas for all 19 non-abelian groups $12 \le |G| \le 24$** (including $F_{21}$, $S_4$, $\mathrm{SL}_2(\mathbb{F}_3)$). | Infinite families & exact group atlas |
| **$F_{11}, F_{12}$** | `SaturationErdos160AndShannonF11F12.lean` | Quadratic $3$-AP saturation lower bound $2N \le 3k^2-k$, exact $s_3(13..16)=4$, exact $s_3(17)=5$, witnesses $s_3(18..28)$; **Erdős #160 records $h(45) \le 6$ & $h(60) \le 7$**; **exact Maker–Breaker 3-AP dual thresholds $M_{\mathrm{MF}}(3)=5$ & $M_{\mathrm{BF}}(3)=10$** ($2:1$ amplification); **unconditional all-$j \ge 1$ $C_{16j+1}$ $D=4$ Shannon infinite family** $j(16j+1)^3$; and **7 new $D=8$ odd-cycle Shannon records** ($C_{21}, C_{25}, C_{41}, C_{45}, C_{53}, C_{57}, C_{61}$). | Infinite family, exact games & records |

---

## Independent Verification & Reproduction

```bash
# 1. Build all 12 zero-Mathlib Lean 4.36.0 modules + Palomar Challenge/Solution + VerifyAxioms
lake build TenFrontiers VerifyAxioms Challenge Solution

# 2. Verify all 82 crown theorems' axiom footprints match audit_artifacts/verify_axioms_output.txt
lake env lean VerifyAxioms.lean

# 3. Independent external kernel replay (zero trust in Lake cache)
lake env leanchecker --fresh TenFrontiers
lake env leanchecker --fresh Solution

# 4. Run AST-audited zero-float Python oracle (0 ast.Div, 0 float, 12 negative controls + live sorry-tamper check)
python3 scripts/verify_ten_frontiers.py --tamper-test

# 5. Verify cryptographic SHA-256 manifest
sha256sum -c CHECKSUMS.sha256
```

Palomar verification packaging is included via [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json), and [`formalization.yaml`](formalization.yaml).

---

## Verbatim `#print axioms` Output (`VerifyAxioms.lean` — 82 Crown Theorems)

Every single audited crown theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (4 axiom-free, 13 strictly constructive without `Classical.choice`, 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, 0 custom axioms). Exact verbatim output from [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt):

```text
'TenFrontiers.KelleyMekaF01.kmNorm2m_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.KelleyMekaF01.kmNorm2m_mono_doubling' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.KelleyMekaF01.kmNorm2_eq_addEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.KelleyMekaF01.threeAPFree_odd_energy_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.KelleyMekaF01.threeAPFree_odd_popular_sum_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.KelleyMekaF01.separable_convex_dM2_behrend_lock' depends on axioms: [propext, Quot.sound]
'TenFrontiers.KelleyMekaF01.kelley_meka_log_loss_accounting' depends on axioms: [propext, Quot.sound]
'TenFrontiers.GowersNilpotentF03F04.gvn_4ap_u3_control' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.GowersNilpotentF03F04.green13_f5_quadric_4ap_skew' does not depend on any axioms
'TenFrontiers.GowersNilpotentF03F04.quadratic_variety_2dR_no_tower' depends on axioms: [propext, Quot.sound]
'TenFrontiers.GowersNilpotentF03F04.cubic_cascade_vs_conditioned_separation' depends on axioms: [propext, Quot.sound]
'TenFrontiers.GowersNilpotentF03F04.UT4.ut4_three_step_nilpotent' depends on axioms: [propext, Quot.sound]
'TenFrontiers.GowersNilpotentF03F04.UT4.ut4_exact_class_three' does not depend on any axioms
'TenFrontiers.GowersNilpotentF03F04.killerA_power_root_collapse' depends on axioms: [propext, Quot.sound]
'TenFrontiers.GowersNilpotentF03F04.multiplicative_jump_growth' depends on axioms: [propext, Quot.sound]
'TenFrontiers.Tier7RankinF05.all_tier_rankin_baseline_identities' does not depend on any axioms
'TenFrontiers.Tier7RankinF05.tier7_all_64_lengths_beat_rankin_56' depends on axioms: [propext, Quot.sound]
'TenFrontiers.Tier7RankinF05.total_certified_rankin_lengths_126' does not depend on any axioms
'TenFrontiers.ExactExtremalsF07.exact_c2_z7_eq_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.exact_r3_f5sq_eq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.exact_r5_f5sq_eq_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_269_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_277_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_281_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_293_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_313_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_317_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_337_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_349_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_353_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_373_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_389_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_397_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_401_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_409_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_421_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ExactExtremalsF07.paley_433_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.PalILPAndConvexF08.cyclic_goutam_pal_complete_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.PalILPAndConvexF08.cyclic_goutam_pal_five_exceptions_exact' depends on axioms: [propext]
'TenFrontiers.PalILPAndConvexF08.k4_ilp_refutes_naive_binary_optimality' depends on axioms: [propext]
'TenFrontiers.PalILPAndConvexF08.universal_sos8_5x5_psd' depends on axioms: [propext, Quot.sound]
'TenFrontiers.PalILPAndConvexF08.cyclic_sa1_all_k_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.PartitionRankF09.naslund_all_order_partition_rank_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.PartitionRankF09.order4_unbounded_srank_vs_prank_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.PartitionRankF09.rank1_trilinear_zero_fraction_all_p' depends on axioms: [propext, Quot.sound]
'TenFrontiers.NonAbelianF10.FinAbGroup.dih_prog3APFree_iff' depends on axioms: [propext]
'TenFrontiers.NonAbelianF10.FinAbGroup.dih_exact_double_card' depends on axioms: [propext, Quot.sound]
'TenFrontiers.NonAbelianF10.heis_all_odd_prime_anisotropic_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.NonAbelianF10.heis_f5_tight_25_to_30' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_D12' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_Dic12' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_D14' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_D16' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_Q16' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_QD16' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_M16' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_C4sdC4' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_D8xC2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_Q8xC2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_D18' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_S3xC3' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_DihC3sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_D20' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_Dic20' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_F20' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_F21' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_S4' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.NonAbelianF10.exact_SL2F3' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.sat3_quadratic_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.exact_saturation_s3_13_to_28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.center_vs_boundary_3ap_degree_contrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.erdos160_h45_le_6_and_h60_le_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.exact_maker_breaker_3ap_dual_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.shannon_c16j1_d4_infinite_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.c21_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.c25_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.c41_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.c45_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.c53_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.c57_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.SatErdos160ShannonF11F12.c61_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'TenFrontiers.ten_frontiers_master_crown_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## AI-Assistance Disclosure

AI systems were used during computational witness search, Lean 4.36.0 proof engineering, verification scripting, and manuscript typesetting under the direction and verification of Alexander Stephen Donahue. Every mathematical claim rests strictly on kernel-checked Lean 4.36.0 proof terms independently replayed by `leanchecker --fresh` and checked by the exact-arithmetic Python oracle.
