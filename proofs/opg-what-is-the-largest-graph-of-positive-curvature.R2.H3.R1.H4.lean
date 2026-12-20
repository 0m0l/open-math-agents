import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1
import Mathlib

/-!
# Proof of `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1.H4`

Proves `faceSize r d ≤ 41` via belt discharging, then applies `1/105` dart-weighted discharging
(including triangle-apex charge for crowded `40`/`41`-gons) to obtain `2 - n / 105 > 0`, contradicting `210 ≤ n`.
-/

namespace OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H4

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

open Finset (mem_filter mem_univ mem_union mem_erase mem_insert mem_singleton sum_congr sum_const sum_le_sum sum_nonneg sum_add_distrib sum_sub_distrib sum_fiberwise sum_bij sum_union sum_ite_eq card_univ card_bij card_le_card card_union_of_disjoint card_erase_of_mem card_pos card_eq_zero disjoint_left eq_empty_iff_forall_notMem single_le_sum subset_univ)
open List (mem_cons not_mem_nil)
open Equiv (apply_symm_apply symm_apply_apply)
open SimpleGraph.Dart (symm_symm)
private noncomputable abbrev Fz {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart) (d : G.Dart) := faceSize r d
private abbrev Fp {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart) := faceSuccessor r
private abbrev EP := Equiv.Perm
open Finset (univ)
open ZMod (val_lt natCast_zmod_val val_natCast)
open Function (iterate_succ iterate_zero)
private noncomputable abbrev Kv {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart) (v : Fin n) := curvature r v


section BasicPerm
private lemma j3 {α : Type*} [Fintype α] [DecidableEq α]
   (π : EP α) (x : α) :
   let m := (univ.filter (fun y => π.SameCycle x y)).card
   0 < m ∧
   π^[m] x = x ∧
   (∀ i j : ℕ, i < m → j < m → π^[i] x = π^[j] x → i = j) ∧
   (∀ y, π.SameCycle x y ↔ ∃ i < m, π^[i] x = y) := by
 intro m
 have hmem0 : x ∈ univ.filter (fun y => π.SameCycle x y) := by
   simp [Equiv.Perm.SameCycle.refl]
 have hm_pos : 0 < m := card_pos.mpr ⟨x, hmem0⟩
 have h_exists_pos : ∃ k : ℕ, 0 < k ∧ π^[k] x = x := by
   have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
   obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card α + 1) => π^[t.val] x) hcard
   wlog hlt : i.val < j.val generalizing i j
   · exact this j i hij.symm heq.symm (by omega)
   refine ⟨j.val - i.val, by omega, ?_⟩
   have h1 : π^[i.val] (π^[j.val - i.val] x) = π^[i.val] x := by
     rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
   exact (π.iterate_eq_pow i.val ▸ (π ^ i.val).injective) h1
 let d := Nat.find h_exists_pos
 have hd_pos : 0 < d := (Nat.find_spec h_exists_pos).1
 have hd_eq : π^[d] x = x := (Nat.find_spec h_exists_pos).2
 have hd_min : ∀ k, 0 < k → k < d → π^[k] x ≠ x := fun k hk hlt => by
   intro heq; exact Nat.find_min h_exists_pos hlt ⟨hk, heq⟩
 have hinj : ∀ i j : ℕ, i < d → j < d → π^[i] x = π^[j] x → i = j := by
   intro i j hi hj heq
   by_contra hne
   wlog hlt : i < j generalizing i j
   · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
   have h1 : π^[i] (π^[j - i] x) = π^[i] x := by
     rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
   have h2 : π^[j - i] x = x := (π.iterate_eq_pow i ▸ (π ^ i).injective) h1
   exact hd_min (j - i) (by omega) (by omega) h2
 have hmod : ∀ t : ℕ, π^[t] x = π^[t % d] x := by
   intro t
   have hq : ∀ q : ℕ, π^[d * q] x = x := by
     intro q
     induction q with
     | zero => simp
     | succ q ih =>
       rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hd_eq]
   conv_lhs => rw [← Nat.div_add_mod t d, add_comm, Function.iterate_add_apply, hq]
 have hzpow : ∀ z : ℤ, ∃ i < d, (π ^ z) x = π^[i] x := by
   intro z
   refine ⟨(z % (d : ℤ)).toNat, ?_, ?_⟩
   · have h0 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by omega)
     have h1 : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (by omega)
     omega
   · have hd_zpow : (π ^ (d : ℤ)) x = x := by
       rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hd_eq
     have hq : ∀ q : ℤ, (π ^ ((d : ℤ) * q)) x = x := by
       intro q
       induction q using Int.induction_on with
       | zero => simp
       | succ n ih =>
         have : (d : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * n + d := by ring
         rw [this, zpow_add, Equiv.Perm.mul_apply, hd_zpow, ih]
       | pred n ih =>
         have : (d : ℤ) * (-(n : ℤ) - 1) + d = (d : ℤ) * (-(n : ℤ)) := by ring
         have hstep : (π ^ (d : ℤ)) ((π ^ ((d : ℤ) * (-(n : ℤ) - 1))) x) = x := by
           rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, this, ih]
         exact (π ^ (d : ℤ)).injective (hstep.trans hd_zpow.symm)
     have h0 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by omega)
     have hdiv : z = (d : ℤ) * (z / d) + (z % d) := by rw [Int.emod_def]; ring
     have hcast : ((z % (d : ℤ)).toNat : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg h0
     have hcomm : (π ^ ((d : ℤ) * (z / d))) (π^[(z % (d : ℤ)).toNat] x) =
         π^[(z % (d : ℤ)).toNat] ((π ^ ((d : ℤ) * (z / d))) x) := by
       rw [← Equiv.Perm.coe_pow, ← zpow_natCast]
       rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]
     calc (π ^ z) x = (π ^ ((d : ℤ) * (z / d) + ((z % (d : ℤ)).toNat : ℤ))) x := by rw [hcast, ← hdiv]
       _ = (π ^ ((d : ℤ) * (z / d))) (π^[(z % (d : ℤ)).toNat] x) := by
           rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow]
       _ = π^[(z % (d : ℤ)).toNat] ((π ^ ((d : ℤ) * (z / d))) x) := hcomm
       _ = π^[(z % (d : ℤ)).toNat] x := by rw [hq]
 have hiff : ∀ y, π.SameCycle x y ↔ ∃ i < d, π^[i] x = y := by
   intro y
   constructor
   · rintro ⟨z, rfl⟩
     obtain ⟨i, hi, hzi⟩ := hzpow z
     exact ⟨i, hi, hzi.symm⟩
   · rintro ⟨i, _, rfl⟩
     exact ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
 have hfilt : univ.filter (fun y => π.SameCycle x y) =
     (Finset.range d).image (fun i => π^[i] x) := by
   ext y
   simp only [mem_filter, mem_univ, true_and, Finset.mem_image, Finset.mem_range]
   exact hiff y
 have hmd : m = d := by
   change (univ.filter (fun y => π.SameCycle x y)).card = d
   rw [hfilt, Finset.card_image_of_injOn, Finset.card_range]
   intro i hi j hj heq
   exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
 rw [hmd]
 exact ⟨hd_pos, hd_eq, hinj, hiff⟩
private lemma c4 {α : Type*} [Fintype α] [DecidableEq α]
   (π : EP α) (x : α) (t : ℕ) :
   let m := (univ.filter (fun y => π.SameCycle x y)).card
   π^[t] x = π^[t % m] x := by
 intro m
 have ⟨hm_pos, hm_eq, _, _⟩ := j3 π x
 have hq : ∀ q : ℕ, π^[m * q] x = x := by
   intro q
   induction q with
   | zero => simp
   | succ q ih =>
     rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hm_eq]
 conv_lhs => rw [← Nat.div_add_mod t m, add_comm, Function.iterate_add_apply, hq]
end BasicPerm
section BasicMap
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private lemma z7 (r : EP G.Dart) (d : G.Dart) :
   Fp r d = r d.symm := rfl
private lemma g3 (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
   (r d).fst = d.fst :=
 ((hr d (r d)).mp ⟨1, by simp⟩).symm
private lemma K0 (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
   (r.symm d).fst = d.fst :=
 ((hr d (r.symm d)).mp ⟨-1, by simp⟩).symm
private lemma k0 (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
   (Fp r d).fst = d.snd := by
 rw [z7, g3 r hr]
 rfl
private lemma Z2 (r : EP G.Dart) (d : G.Dart) :
   (Fp r).symm d = (r.symm d).symm := rfl
private lemma g0 [Fintype G.Dart] (r : EP G.Dart) (d : G.Dart)
   [DecidablePred ((Fp r).SameCycle d)] :
   Fz r d = (univ.filter (fun e => (Fp r).SameCycle d e)).card := by
 unfold Fz faceSize
 rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
private lemma q6 (r : EP G.Dart) {d e : G.Dart}
   (h : (Fp r).SameCycle d e) : Fz r d = Fz r e := by
 unfold Fz faceSize
 exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
   ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))
private lemma w5 (r : EP G.Dart) (d : G.Dart) :
   Fz r (Fp r d) = Fz r d :=
 q6 r (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
private lemma y3 (r : EP G.Dart) (d : G.Dart) :
   Fz r (r d) = Fz r d.symm := by
 have h : Fp r d.symm = r d := by simp [z7]
 rw [← h, w5]
private lemma k4 [DecidableRel G.Adj] (v : Fin n) :
   (univ.filter (fun d : G.Dart => d.fst = v)).card = Nat.card (G.neighborSet v) := by
 classical
 rw [Nat.card_eq_fintype_card]
 have e : {d : G.Dart // d.fst = v} ≃ G.neighborSet v :=
   { toFun := fun d => ⟨d.1.snd, by rcases d with ⟨d, rfl⟩; exact d.adj⟩
     invFun := fun w => ⟨⟨(v, w.1), w.2⟩, rfl⟩
     left_inv := fun ⟨⟨⟨u, w⟩, h⟩, hu⟩ => by
       subst hu; rfl
     right_inv := fun ⟨w, hw⟩ => rfl }
 rw [← Fintype.card_subtype]
 exact Fintype.card_congr e
private lemma f7 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
   [DecidablePred (r.SameCycle d)] :
   (univ.filter (fun e => r.SameCycle d e)).card = Nat.card (G.neighborSet d.fst) := by
 rw [← k4]
 congr 1
 ext e
 simp only [mem_filter, mem_univ, true_and, hr, eq_comm]
private lemma U3 [DecidableRel G.Adj] (r : EP G.Dart) :
   ∑ d, (Fz r d : ℚ)⁻¹ = Nat.card (Quot (Fp r).SameCycle) := by
 classical
 let p := Fp r
 let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
 let q : G.Dart → Q := Quotient.mk _
 let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
 let : Fintype Q := Fintype.ofFinite _
 let fiber (a : Q) := univ.filter fun d => q d = a
 have size (d : G.Dart) : Fz r d = (fiber (q d)).card := by
   unfold Fz faceSize
   have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
     show p.SameCycle d e ↔ q e = q d from
       ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
   rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
 simp_rw [size]
 rw [← sum_fiberwise univ q]
 have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
   have hn : (fiber a).Nonempty := by
     obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
     exact ⟨d, by simp [fiber, q]⟩
   calc
     _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
       apply sum_congr rfl
       intro d hd
       rw [(mem_filter.mp hd).2]
     _ = 1 := by
       have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
       simp [nsmul_eq_mul, ne_of_gt hpos]
 change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
 simp [one, Nat.card_eq_fintype_card]
private lemma V7 (G : SimpleGraph (Fin n)) (r : EP G.Dart)
   (he : n + Nat.card (Quot (Fp r).SameCycle) = Nat.card G.edgeSet + 2) :
   ∑ v, curvature r v = 2 := by
 classical
 have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
   exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
     G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
     ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
 have euler : (n : ℚ) + Nat.card (Quot (Fp r).SameCycle) =
     Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast he
 simp only [curvature, sum_add_distrib, sum_sub_distrib, ← Finset.sum_div,
   sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
   sum_fiberwise, U3, hand]
 linarith
private lemma u7 (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (d : G.Dart) :
   (Fz r d : ℚ)⁻¹ ≤ 1 / 3 := by
 have h3 : (3 : ℚ) ≤ Fz r d := by exact_mod_cast hf d
 rw [one_div]
 exact inv_anti₀ (by norm_num) h3
private lemma k6 [DecidableRel G.Adj] (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (v : Fin n) (S : Finset G.Dart)
   (hS : ∀ d ∈ S, d.fst = v) :
   Kv r v ≤
     1 - (Nat.card (G.neighborSet v) : ℚ) / 6 - (S.card : ℚ) / 3 +
     ∑ d ∈ S, (Fz r d : ℚ)⁻¹ := by
 classical
 let D := univ.filter (fun d : G.Dart => d.fst = v)
 have hSD : S ⊆ D := fun d hd => mem_filter.mpr ⟨mem_univ d, hS d hd⟩
 have hDcard : D.card = Nat.card (G.neighborSet v) := k4 v
 have hsplit : ∑ d ∈ D, (Fz r d : ℚ)⁻¹ =
     (∑ d ∈ S, (Fz r d : ℚ)⁻¹) + ∑ d ∈ D \ S, (Fz r d : ℚ)⁻¹ := by
   rw [add_comm, Finset.sum_sdiff hSD]
 have hrest : ∑ d ∈ D \ S, (Fz r d : ℚ)⁻¹ ≤ ((D \ S).card : ℚ) / 3 := by
   calc ∑ d ∈ D \ S, (Fz r d : ℚ)⁻¹
       ≤ ∑ _d ∈ D \ S, (1 / 3 : ℚ) := sum_le_sum (fun d _ => u7 r hf d)
     _ = ((D \ S).card : ℚ) / 3 := by simp [nsmul_eq_mul, div_eq_mul_inv]
 have hsdiff : ((D \ S).card : ℚ) = (Nat.card (G.neighborSet v) : ℚ) - (S.card : ℚ) := by
   have hc : (D \ S).card + S.card = D.card := Finset.card_sdiff_add_card_eq_card hSD
   have hq : ((D \ S).card : ℚ) + (S.card : ℚ) = (Nat.card (G.neighborSet v) : ℚ) := by
     exact_mod_cast (hc.trans hDcard)
   linarith
 have hcurv : Kv r v = 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 +
     ∑ d ∈ D, (Fz r d : ℚ)⁻¹ := by
   unfold Kv curvature
   congr 1
   apply sum_congr _ (fun _ _ => rfl)
   ext x; simp [D]
 linarith
private lemma k7 (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v) (v : Fin n) :
   Nat.card (G.neighborSet v) ≤ 5 := by
 classical
 have hle := k6 r hf v ∅ (by simp)
 simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, Finset.sum_empty, add_zero] at hle
 have hpos := hk v
 have hlt : (Nat.card (G.neighborSet v) : ℚ) < 6 := by linarith
 have : Nat.card (G.neighborSet v) < 6 := by exact_mod_cast hlt
 omega
private lemma v8 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
   let m := Nat.card (G.neighborSet d.fst)
   r^[m] d = d ∧
   (∀ i j : ℕ, i < m → j < m → r^[i] d = r^[j] d → i = j) ∧
   univ.filter (fun e : G.Dart => e.fst = d.fst) =
     (Finset.range m).image (fun i => r^[i] d) := by
 classical
 intro m
 have hm : (univ.filter (fun e => r.SameCycle d e)).card = m := f7 r hr d
 have ⟨_, hper, hinj, hiff⟩ := j3 r d
 rw [hm] at hper hinj hiff
 refine ⟨hper, hinj, ?_⟩
 ext e
 simp only [mem_filter, mem_univ, true_and, Finset.mem_image, Finset.mem_range]
 rw [← hiff e, hr d e, eq_comm]
private lemma w3 (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
   (hdeg : Nat.card (G.neighborSet d.fst) = 3) :
   r (r (r d)) = d ∧
   d ≠ r d ∧ d ≠ r (r d) ∧ r d ≠ r (r d) ∧
   Kv r d.fst = -1 / 2 + (Fz r d : ℚ)⁻¹ +
     (Fz r (r d) : ℚ)⁻¹ + (Fz r (r (r d)) : ℚ)⁻¹ := by
 classical
 have ⟨hper, hinj, hfilt⟩ := v8 r hr d
 rw [hdeg] at hper hinj hfilt
 have h01 : d ≠ r d := fun h => by have := hinj 0 1 (by omega) (by omega) h; omega
 have h02 : d ≠ r (r d) := fun h => by have := hinj 0 2 (by omega) (by omega) h; omega
 have h12 : r d ≠ r (r d) := fun h => by have := hinj 1 2 (by omega) (by omega) h; omega
 have hper' : r (r (r d)) = d := by simpa [Function.iterate_succ_apply'] using hper
 refine ⟨hper', h01, h02, h12, ?_⟩
 have hcurv : Kv r d.fst = 1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
     ∑ e ∈ univ.filter (fun e : G.Dart => e.fst = d.fst), (Fz r e : ℚ)⁻¹ := by
   unfold Kv curvature; convert rfl using 2
 rw [hcurv, hfilt, hdeg]
 have hrange : (Finset.range 3).image (fun i => r^[i] d) = {d, r d, r (r d)} := by
   ext x; simp [Finset.mem_range]
   constructor
   · rintro ⟨i, hi, rfl⟩
     interval_cases i <;> simp [Function.iterate_succ_apply']
   · rintro (rfl | rfl | rfl)
     · exact ⟨0, by omega, rfl⟩
     · exact ⟨1, by omega, rfl⟩
     · exact ⟨2, by omega, rfl⟩
 rw [hrange, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
 · norm_num; ring
 · simp [h12]
 · simp [h01, h02]
private lemma u1 (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
   (hdeg : Nat.card (G.neighborSet d.fst) = 4) :
   r (r (r (r d))) = d ∧
   ([d, r d, r (r d), r (r (r d))]).Nodup ∧
   Kv r d.fst = -1 + (Fz r d : ℚ)⁻¹ + (Fz r (r d) : ℚ)⁻¹ +
     (Fz r (r (r d)) : ℚ)⁻¹ + (Fz r (r (r (r d))) : ℚ)⁻¹ := by
 classical
 have ⟨hper, hinj, hfilt⟩ := v8 r hr d
 rw [hdeg] at hper hinj hfilt
 have hne : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → r^[i] d ≠ r^[j] d :=
   fun i j hi hj hne heq => hne (hinj i j hi hj heq)
 have h01 : d ≠ r d := hne 0 1 (by omega) (by omega) (by omega)
 have h02 : d ≠ r (r d) := hne 0 2 (by omega) (by omega) (by omega)
 have h03 : d ≠ r (r (r d)) := hne 0 3 (by omega) (by omega) (by omega)
 have h12 : r d ≠ r (r d) := hne 1 2 (by omega) (by omega) (by omega)
 have h13 : r d ≠ r (r (r d)) := hne 1 3 (by omega) (by omega) (by omega)
 have h23 : r (r d) ≠ r (r (r d)) := hne 2 3 (by omega) (by omega) (by omega)
 have hper' : r (r (r (r d))) = d := by simpa [Function.iterate_succ_apply'] using hper
 refine ⟨hper', by simp [h01, h02, h03, h12, h13, h23], ?_⟩
 have hcurv : Kv r d.fst = 1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
     ∑ e ∈ univ.filter (fun e : G.Dart => e.fst = d.fst), (Fz r e : ℚ)⁻¹ := by
   unfold Kv curvature; convert rfl using 2
 rw [hcurv, hfilt, hdeg]
 have hrange : (Finset.range 4).image (fun i => r^[i] d) = {d, r d, r (r d), r (r (r d))} := by
   ext x; simp [Finset.mem_range]
   constructor
   · rintro ⟨i, hi, rfl⟩
     interval_cases i <;> simp [Function.iterate_succ_apply']
   · rintro (rfl | rfl | rfl | rfl)
     · exact ⟨0, by omega, rfl⟩
     · exact ⟨1, by omega, rfl⟩
     · exact ⟨2, by omega, rfl⟩
     · exact ⟨3, by omega, rfl⟩
 rw [hrange, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
 · norm_num; ring
 · simp [h23]
 · simp [h12, h13]
 · simp [h01, h02, h03]
private lemma m4 (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
   (hdeg : Nat.card (G.neighborSet d.fst) = 5) :
   r (r (r (r (r d)))) = d ∧
   ([d, r d, r (r d), r (r (r d)), r (r (r (r d)))]).Nodup ∧
   Kv r d.fst = -3 / 2 + (Fz r d : ℚ)⁻¹ + (Fz r (r d) : ℚ)⁻¹ +
     (Fz r (r (r d)) : ℚ)⁻¹ + (Fz r (r (r (r d))) : ℚ)⁻¹ +
     (Fz r (r (r (r (r d)))) : ℚ)⁻¹ := by
 classical
 have ⟨hper, hinj, hfilt⟩ := v8 r hr d
 rw [hdeg] at hper hinj hfilt
 have hne : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → r^[i] d ≠ r^[j] d :=
   fun i j hi hj hne heq => hne (hinj i j hi hj heq)
 have h01 : d ≠ r d := hne 0 1 (by omega) (by omega) (by omega)
 have h02 : d ≠ r (r d) := hne 0 2 (by omega) (by omega) (by omega)
 have h03 : d ≠ r (r (r d)) := hne 0 3 (by omega) (by omega) (by omega)
 have h04 : d ≠ r (r (r (r d))) := hne 0 4 (by omega) (by omega) (by omega)
 have h12 : r d ≠ r (r d) := hne 1 2 (by omega) (by omega) (by omega)
 have h13 : r d ≠ r (r (r d)) := hne 1 3 (by omega) (by omega) (by omega)
 have h14 : r d ≠ r (r (r (r d))) := hne 1 4 (by omega) (by omega) (by omega)
 have h23 : r (r d) ≠ r (r (r d)) := hne 2 3 (by omega) (by omega) (by omega)
 have h24 : r (r d) ≠ r (r (r (r d))) := hne 2 4 (by omega) (by omega) (by omega)
 have h34 : r (r (r d)) ≠ r (r (r (r d))) := hne 3 4 (by omega) (by omega) (by omega)
 have hper' : r (r (r (r (r d)))) = d := by simpa [Function.iterate_succ_apply'] using hper
 refine ⟨hper', by simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34], ?_⟩
 have hcurv : Kv r d.fst = 1 - (Nat.card (G.neighborSet d.fst) : ℚ) / 2 +
     ∑ e ∈ univ.filter (fun e : G.Dart => e.fst = d.fst), (Fz r e : ℚ)⁻¹ := by
   unfold Kv curvature; convert rfl using 2
 rw [hcurv, hfilt, hdeg]
 have hrange : (Finset.range 5).image (fun i => r^[i] d) =
     {d, r d, r (r d), r (r (r d)), r (r (r (r d)))} := by
   ext x; simp [Finset.mem_range]
   constructor
   · rintro ⟨i, hi, rfl⟩
     interval_cases i <;> simp [Function.iterate_succ_apply']
   · rintro (rfl | rfl | rfl | rfl | rfl)
     · exact ⟨0, by omega, rfl⟩
     · exact ⟨1, by omega, rfl⟩
     · exact ⟨2, by omega, rfl⟩
     · exact ⟨3, by omega, rfl⟩
     · exact ⟨4, by omega, rfl⟩
 rw [hrange, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
   Finset.sum_singleton]
 · norm_num; ring
 · simp [h34]
 · simp [h23, h24]
 · simp [h12, h13, h14]
 · simp [h01, h02, h03, h04]
private lemma q4 (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v) (v : Fin n)
   (d1 d2 : G.Dart) (h1 : d1.fst = v) (h2 : d2.fst = v) (hne : d1 ≠ d2)
   (hs1 : Fz r d1 = 4) (hs2 : Fz r d2 = 4) :
   Nat.card (G.neighborSet v) ≤ 4 := by
 classical
 have hle := k6 r hf v {d1, d2} (by
   intro x hx; simp only [mem_insert, mem_singleton] at hx
   rcases hx with rfl | rfl <;> assumption)
 rw [Finset.card_pair hne, Finset.sum_pair hne, hs1, hs2] at hle
 have hpos := hk v
 have hlt : (Nat.card (G.neighborSet v) : ℚ) < 5 := by linarith
 have : Nat.card (G.neighborSet v) < 5 := by exact_mod_cast hlt
 omega
private lemma e4 (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v) (v : Fin n)
   (S : Finset G.Dart) (hcard : S.card = 4) (hfst : ∀ d ∈ S, d.fst = v)
   (hsize : ∀ d ∈ S, Fz r d = 4) : False := by
 classical
 have hle := k6 r hf v S hfst
 have hsum : ∑ d ∈ S, (Fz r d : ℚ)⁻¹ = 1 := by
   calc ∑ d ∈ S, (Fz r d : ℚ)⁻¹
       = ∑ _d ∈ S, (4 : ℚ)⁻¹ := sum_congr rfl (fun d hd => by rw [hsize d hd]; norm_num)
     _ = 1 := by rw [sum_const, hcard]; norm_num
 have hdeg : 4 ≤ Nat.card (G.neighborSet v) := by
   rw [← k4, ← hcard]
   exact card_le_card (fun d hd => mem_filter.mpr ⟨mem_univ d, hfst d hd⟩)
 have hdegq : (4 : ℚ) ≤ Nat.card (G.neighborSet v) := by exact_mod_cast hdeg
 rw [hcard, hsum] at hle
 have hpos := hk v
 linarith
private lemma Y4 (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v) (v : Fin n)
   (d : G.Dart) (h1 : d.fst = v) (hs : Fz r d = 6) :
   Nat.card (G.neighborSet v) ≤ 4 := by
 classical
 have hle := k6 r hf v {d} (by simp [h1])
 rw [Finset.card_singleton, Finset.sum_singleton, hs] at hle
 have hpos := hk v
 have hlt : (Nat.card (G.neighborSet v) : ℚ) < 5 := by linarith
 have : Nat.card (G.neighborSet v) < 5 := by exact_mod_cast hlt
 omega
private lemma Y8 (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v) (v : Fin n)
   (d1 d2 d3 : G.Dart) (h1 : d1.fst = v) (h2 : d2.fst = v) (h3 : d3.fst = v)
   (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3)
   (hs1 : Fz r d1 = 4) (hs2 : Fz r d2 = 4) (hs3 : Fz r d3 = 6) :
   Nat.card (G.neighborSet v) ≤ 3 := by
 classical
 let S : Finset G.Dart := {d1, d2, d3}
 have hcard : S.card = 3 := by
   rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
   simp [h12, h13]
 have hle := k6 r hf v S (by
   intro x hx; simp only [S, mem_insert, mem_singleton] at hx
   rcases hx with rfl | rfl | rfl <;> assumption)
 have hsum : ∑ d ∈ S, (Fz r d : ℚ)⁻¹ = 2 / 3 := by
   simp only [S]
   rw [Finset.sum_insert, Finset.sum_pair h23, hs1, hs2, hs3]
   · norm_num
   · simp [h12, h13]
 rw [hcard, hsum] at hle
 have hpos := hk v
 have hlt : (Nat.card (G.neighborSet v) : ℚ) < 4 := by linarith
 have : Nat.card (G.neighborSet v) < 4 := by exact_mod_cast hlt
 omega
private lemma V8 {r : EP G.Dart} {k : ℕ} {d1 d2 : G.Dart}
   (hcyc : (Fp r).SameCycle d1 d2)
   (hsz1 : Fz r d1 = 3)
   (hl2 : k ≤ Fz r d2.symm)
   (hsmall1 : Fz r (Fp r d1).symm < k)
   (hsmall2 : Fz r (Fp r (Fp r d1)).symm < k) :
   d1 = d2 := by
 classical
 have hcard : (univ.filter (fun e => (Fp r).SameCycle d1 e)).card = 3 := by
   rw [← g0]; exact hsz1
 have ⟨_, _, _, hiff⟩ := j3 (Fp r) d1
 rw [hcard] at hiff
 obtain ⟨i, hi, rfl⟩ := (hiff d2).mp hcyc
 interval_cases i
 · rfl
 · exfalso; simp only [Function.iterate_one] at hl2; omega
 · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hl2; omega
private lemma l9 {x y : G.Dart} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
 rcases x with ⟨⟨x1, x2⟩, hx⟩
 rcases y with ⟨⟨y1, y2⟩, hy⟩
 dsimp at h1 h2
 subst h1; subst h2; rfl
private lemma q7 (r : EP G.Dart) (x : G.Dart) :
   (Fp r)^[Fz r x] x = x := by
 classical
 have ⟨_, hper, _, _⟩ := j3 (Fp r) x
 rw [← g0] at hper
 exact hper
private lemma u0 (r : EP G.Dart) {x : G.Dart} (h : Fz r x = 3) :
   Fp r (Fp r (Fp r x)) = x ∧
   Fp r (Fp r x) = (r.symm x).symm := by
 have hper := q7 r x
 rw [h] at hper
 have h3 : Fp r (Fp r (Fp r x)) = x := by
   simpa [Function.iterate_succ_apply'] using hper
 refine ⟨h3, ?_⟩
 apply (Fp r).injective
 rw [h3, z7, symm_symm, apply_symm_apply]
private lemma U1 (r : EP G.Dart) {x : G.Dart} (h : Fz r x = 4) :
   Fp r (Fp r (Fp r (Fp r x))) = x ∧
   Fp r (Fp r (Fp r x)) = (r.symm x).symm := by
 have hper := q7 r x
 rw [h] at hper
 have h4 : Fp r (Fp r (Fp r (Fp r x))) = x := by
   simpa [Function.iterate_succ_apply'] using hper
 refine ⟨h4, ?_⟩
 apply (Fp r).injective
 rw [h4, z7, symm_symm, apply_symm_apply]
private lemma c0 (r : EP G.Dart) {x : G.Dart} (h : Fz r x = 5) :
   Fp r (Fp r (Fp r (Fp r (Fp r x)))) = x := by
 have hper := q7 r x
 rw [h] at hper
 simpa [Function.iterate_succ_apply'] using hper
private lemma c9 (r : EP G.Dart) {x : G.Dart} (h : Fz r x = 6) :
   Fp r (Fp r (Fp r (Fp r (Fp r (Fp r x))))) = x := by
 have hper := q7 r x
 rw [h] at hper
 simpa [Function.iterate_succ_apply'] using hper
end BasicMap
section GiantFace
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : EP G.Dart} {a : G.Dart} {k : ℕ}
private def z5 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
 (Fp r)^[i.val] a
private def w1 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Fin n :=
 (z5 r a k i).fst
private noncomputable def z0 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : ℕ :=
 Fz r (z5 r a k i).symm
private def z2 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
 r (z5 r a k i)
private def y8 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
 r (r (z5 r a k i))
private lemma m0 (hka : Fz r a = k) (hk0 : 0 < k) (i : ZMod k) :
   Fp r (z5 r a k i) = z5 r a k (i + 1) := by
 classical
 have : NeZero k := ⟨by omega⟩
 have hcard : (univ.filter (fun e => (Fp r).SameCycle a e)).card = k := by
   rw [← g0]; exact hka
 unfold z5
 rw [← Function.iterate_succ_apply' (Fp r) i.val a]
 have hmod := c4 (Fp r) a (i.val + 1)
 rw [hcard] at hmod
 rw [hmod]
 congr 1
 rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
private lemma U8 (hka : Fz r a = k) (hk0 : 0 < k) :
   Function.Injective (z5 r a k) := by
 classical
 have : NeZero k := ⟨by omega⟩
 have hcard : (univ.filter (fun e => (Fp r).SameCycle a e)).card = k := by
   rw [← g0]; exact hka
 have ⟨_, _, hinj, _⟩ := j3 (Fp r) a
 rw [hcard] at hinj
 intro i j hij
 have hv : i.val = j.val := hinj i.val j.val i.val_lt j.val_lt hij
 exact ZMod.val_injective k hv
private lemma Z5 (i : ZMod k) :
   (Fp r).SameCycle a (z5 r a k i) := by
 refine ⟨(i.val : ℤ), ?_⟩
 rw [zpow_natCast, Equiv.Perm.coe_pow]
 rfl
private lemma w0 (hka : Fz r a = k) (i : ZMod k) :
   Fz r (z5 r a k i) = k := by
 rw [← q6 r (Z5 i), hka]
private lemma g6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hka : Fz r a = k) (hk0 : 0 < k) (i : ZMod k) :
   (z5 r a k i).snd = w1 r a k (i + 1) := by
 rw [w1, ← m0 hka hk0 i, k0 r hr]
private lemma v1 (hka : Fz r a = k) (hk0 : 0 < k) (i : ZMod k) :
   r (z5 r a k (i - 1)).symm = z5 r a k i := by
 have h := m0 hka hk0 (i - 1)
 rw [sub_add_cancel, z7] at h
 exact h
private lemma j4 (_hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) :
   Function.Injective (w1 r a k) := by
 classical
 intro i j hij
 by_contra hne
 have hdne : z5 r a k i ≠ z5 r a k j := fun h => hne (U8 hka (by omega) h)
 have hle := k6 r hf (w1 r a k i) {z5 r a k i, z5 r a k j} (by
   intro x hx
   simp only [mem_insert, mem_singleton] at hx
   rcases hx with rfl | rfl
   · rfl
   · exact hij.symm)
 rw [Finset.card_pair hdne, Finset.sum_pair hdne, w0 hka i, w0 hka j] at hle
 have hdeg : (3 : ℚ) ≤ Nat.card (G.neighborSet (w1 r a k i)) := by
   exact_mod_cast hmin (w1 r a k i)
 have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
 have hinv : (k : ℚ)⁻¹ ≤ 1 / 42 := by
   rw [one_div]; exact inv_anti₀ (by norm_num) hkq
 have hpos := hk (w1 r a k i)
 linarith
private lemma v2 (_hka : Fz r a = k) (i : ZMod k) :
   Fz r (z2 r a k i) = z0 r a k i := by
 exact y3 r (z5 r a k i)
private lemma y4 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (i : ZMod k) :
   (z2 r a k i).fst = w1 r a k i :=
 g3 r hr (z5 r a k i)
private lemma k1 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (i : ZMod k) :
   (y8 r a k i).fst = w1 r a k i := by
 rw [y8, g3 r hr, g3 r hr]; rfl
private lemma b5 (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
   Nat.card (G.neighborSet (w1 r a k i)) ≤ 4 := by
 classical
 have hle := k6 r hf (w1 r a k i) {z5 r a k i} (by simp [w1])
 rw [Finset.card_singleton, Finset.sum_singleton, w0 hka i] at hle
 have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
 have hinv : (k : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq
 have hpos := hk (w1 r a k i)
 have hlt : (Nat.card (G.neighborSet (w1 r a k i)) : ℚ) < 5 := by linarith
 have : Nat.card (G.neighborSet (w1 r a k i)) < 5 := by exact_mod_cast hlt
 omega
private lemma w7 (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
   Nat.card (G.neighborSet (w1 r a k i)) = 3 ∨
   Nat.card (G.neighborSet (w1 r a k i)) = 4 := by
 have h1 := hmin (w1 r a k i)
 have h2 := b5 hf hk hka hk42 i
 omega
private lemma w4 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hdeg : Nat.card (G.neighborSet (w1 r a k i)) = 4) :
   r (y8 r a k i) = (z5 r a k (i - 1)).symm ∧
   z0 r a k (i - 1) = 3 ∧
   z0 r a k i = 3 ∧
   Fz r (y8 r a k i) = 3 ∧
   Kv r (w1 r a k i) = (k : ℚ)⁻¹ := by
 have h1 : (z5 r a k (i - 1)).symm.fst = w1 r a k i := by
   rw [← g3 r hr, v1 hka (by omega) i]; rfl
 have hdeg' : Nat.card (G.neighborSet (z5 r a k (i - 1)).symm.fst) = 4 := by
   rw [h1]; exact hdeg
 obtain ⟨hper, _, hcurv⟩ := u1 r hr (z5 r a k (i - 1)).symm hdeg'
 rw [v1 hka (by omega) i] at hper hcurv
 rw [h1, w0 hka i] at hcurv
 have hrmid : r (y8 r a k i) = (z5 r a k (i - 1)).symm := hper
 have hf1 : 3 ≤ z0 r a k (i - 1) := hf _
 have hf2 : 3 ≤ z0 r a k i := hf _
 have hf3 : 3 ≤ Fz r (y8 r a k i) := hf _
 have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
 have hinvk : (k : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq
 have hpos := hk (w1 r a k i)
 change Kv r (w1 r a k i) = -1 + (z0 r a k (i - 1) : ℚ)⁻¹ + (k : ℚ)⁻¹ +
   (Fz r (z2 r a k i) : ℚ)⁻¹ + (Fz r (y8 r a k i) : ℚ)⁻¹ at hcurv
 rw [v2 hka i] at hcurv
 have hinv1 : (z0 r a k (i - 1) : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
 have hinv2 : (z0 r a k i : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
 have hinv3 : (Fz r (y8 r a k i) : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
 have hs1 : z0 r a k (i - 1) = 3 := by
   by_contra hne
   have h4 : (4 : ℚ) ≤ z0 r a k (i - 1) := by exact_mod_cast (show 4 ≤ z0 r a k (i - 1) by omega)
   have : (z0 r a k (i - 1) : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
   linarith
 have hs2 : z0 r a k i = 3 := by
   by_contra hne
   have h4 : (4 : ℚ) ≤ z0 r a k i := by exact_mod_cast (show 4 ≤ z0 r a k i by omega)
   have : (z0 r a k i : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
   linarith
 have hs3 : Fz r (y8 r a k i) = 3 := by
   by_contra hne
   have h4 : (4 : ℚ) ≤ Fz r (y8 r a k i) := by exact_mod_cast (show 4 ≤ Fz r (y8 r a k i) by omega)
   have : (Fz r (y8 r a k i) : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
   linarith
 refine ⟨hrmid, hs1, hs2, hs3, ?_⟩
 rw [hcurv, hs1, hs2, hs3]
 ring
private lemma u2 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hdeg : Nat.card (G.neighborSet (w1 r a k i)) = 3) :
   r (z2 r a k i) = (z5 r a k (i - 1)).symm ∧
   Kv r (w1 r a k i) = -1 / 2 + (k : ℚ)⁻¹ +
     (z0 r a k (i - 1) : ℚ)⁻¹ + (z0 r a k i : ℚ)⁻¹ ∧
   ((z0 r a k (i - 1) = 3 ∧ z0 r a k i ≤ 6) ∨
    (z0 r a k i = 3 ∧ z0 r a k (i - 1) ≤ 6) ∨
    (z0 r a k (i - 1) = 4 ∧ z0 r a k i = 4)) := by
 have h1 : (z5 r a k (i - 1)).symm.fst = w1 r a k i := by
   rw [← g3 r hr, v1 hka (by omega) i]; rfl
 have hdeg' : Nat.card (G.neighborSet (z5 r a k (i - 1)).symm.fst) = 3 := by
   rw [h1]; exact hdeg
 obtain ⟨hper, _, _, _, hcurv⟩ := w3 r hr (z5 r a k (i - 1)).symm hdeg'
 rw [v1 hka (by omega) i] at hper hcurv
 rw [h1, w0 hka i] at hcurv
 have hrout : r (z2 r a k i) = (z5 r a k (i - 1)).symm := hper
 change Kv r (w1 r a k i) = -1 / 2 + (z0 r a k (i - 1) : ℚ)⁻¹ + (k : ℚ)⁻¹ +
   (Fz r (z2 r a k i) : ℚ)⁻¹ at hcurv
 rw [v2 hka i] at hcurv
 have hcurv' : Kv r (w1 r a k i) = -1 / 2 + (k : ℚ)⁻¹ +
     (z0 r a k (i - 1) : ℚ)⁻¹ + (z0 r a k i : ℚ)⁻¹ := by linarith
 refine ⟨hrout, hcurv', ?_⟩
 set s1 := z0 r a k (i - 1)
 set s2 := z0 r a k i
 have hs1 : 3 ≤ s1 := hf _
 have hs2 : 3 ≤ s2 := hf _
 have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
 have hinvk : (k : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq
 have hpos := hk (w1 r a k i)
 by_cases h13 : s1 = 3
 · left
   refine ⟨h13, ?_⟩
   by_contra hgt
   have h7 : (7 : ℚ) ≤ s2 := by exact_mod_cast (show 7 ≤ s2 by omega)
   have hinv2 : (s2 : ℚ)⁻¹ ≤ 1 / 7 := by rw [one_div]; exact inv_anti₀ (by norm_num) h7
   rw [h13] at hcurv'
   norm_num at hcurv'
   linarith
 · by_cases h23 : s2 = 3
   · right; left
     refine ⟨h23, ?_⟩
     by_contra hgt
     have h7 : (7 : ℚ) ≤ s1 := by exact_mod_cast (show 7 ≤ s1 by omega)
     have hinv1 : (s1 : ℚ)⁻¹ ≤ 1 / 7 := by rw [one_div]; exact inv_anti₀ (by norm_num) h7
     rw [h23] at hcurv'
     norm_num at hcurv'
     linarith
   · right; right
     have hs1_4 : 4 ≤ s1 := by omega
     have hs2_4 : 4 ≤ s2 := by omega
     have h14 : s1 = 4 := by
       by_contra hne
       have h5 : (5 : ℚ) ≤ s1 := by exact_mod_cast (show 5 ≤ s1 by omega)
       have h4 : (4 : ℚ) ≤ s2 := by exact_mod_cast hs2_4
       have hi1 : (s1 : ℚ)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5
       have hi2 : (s2 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
       linarith
     have h24 : s2 = 4 := by
       by_contra hne
       have h5 : (5 : ℚ) ≤ s2 := by exact_mod_cast (show 5 ≤ s2 by omega)
       have h4 : (4 : ℚ) ≤ s1 := by exact_mod_cast hs1_4
       have hi1 : (s1 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
       have hi2 : (s2 : ℚ)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5
       linarith
     exact ⟨h14, h24⟩
private lemma m7 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
   z0 r a k i ≤ 6 := by
 rcases w7 hmin hf hk hka hk42 i with h3 | h4
 · obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 i h3
   rcases hcases with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
 · obtain ⟨_, _, h, _, _⟩ := w4 hr hf hk hka hk42 i h4
   omega
private lemma g8 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (x : G.Dart) (hx : x.fst = w1 r a k i) (hne : x ≠ z5 r a k i) :
   Fz r x ≤ 6 := by
 classical
 have h1 : (z5 r a k (i - 1)).symm.fst = w1 r a k i := by
   rw [← g3 r hr, v1 hka (by omega) i]; rfl
 have ⟨_, _, hfilt⟩ := v8 r hr (z5 r a k (i - 1)).symm
 have hxmem : x ∈ univ.filter (fun e : G.Dart => e.fst = (z5 r a k (i - 1)).symm.fst) :=
   mem_filter.mpr ⟨mem_univ x, hx.trans h1.symm⟩
 rw [hfilt] at hxmem
 simp only [Finset.mem_image, Finset.mem_range] at hxmem
 obtain ⟨t, ht, rfl⟩ := hxmem
 rw [h1] at ht
 rcases w7 hmin hf hk hka hk42 i with h3 | h4
 · rw [h3] at ht
   interval_cases t
   · exact m7 hr hmin hf hk hka hk42 (i - 1)
   · exfalso
     simp only [Function.iterate_one, v1 hka (by omega) i] at hne
     exact hne rfl
   · simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq,
       v1 hka (by omega) i]
     rw [← z2, v2 hka i]
     exact m7 hr hmin hf hk hka hk42 i
 · rw [h4] at ht
   obtain ⟨_, hs1, hs2, hsm, _⟩ := w4 hr hf hk hka hk42 i h4
   interval_cases t
   · change z0 r a k (i - 1) ≤ 6; omega
   · exfalso
     simp only [Function.iterate_one, v1 hka (by omega) i] at hne
     exact hne rfl
   · simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq,
       v1 hka (by omega) i]
     rw [← z2, v2 hka i]; omega
   · simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq,
       v1 hka (by omega) i]
     change Fz r (y8 r a k i) ≤ 6; omega
private lemma w2 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
   Fz r (z2 r a k i).symm = z0 r a k (i - 1) := by
 rcases w7 hmin hf hk hka hk42 i with h3 | h4
 · obtain ⟨hrout, _, _⟩ := u2 hr hf hk hka hk42 i h3
   rw [← y3, hrout]; rfl
 · obtain ⟨_, hs1, _, hsm, _⟩ := w4 hr hf hk hka hk42 i h4
   rw [← y3]
   change Fz r (y8 r a k i) = z0 r a k (i - 1)
   rw [hsm, hs1]
private lemma w6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (_hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
   (Nat.card (G.neighborSet (w1 r a k i)) = 3 →
     r.symm (z5 r a k (i - 1)).symm = z2 r a k i) ∧
   (Nat.card (G.neighborSet (w1 r a k i)) = 4 →
     r.symm (z5 r a k (i - 1)).symm = y8 r a k i) := by
 constructor
 · intro h3
   obtain ⟨hrout, _, _⟩ := u2 hr hf hk hka hk42 i h3
   exact (Equiv.symm_apply_eq r).mpr hrout.symm
 · intro h4
   obtain ⟨hrmid, _, _, _, _⟩ := w4 hr hf hk hka hk42 i h4
   exact (Equiv.symm_apply_eq r).mpr hrmid.symm
private lemma u8 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (h : 4 ≤ z0 r a k i ∨ 4 ≤ z0 r a k (i - 1)) :
   Nat.card (G.neighborSet (w1 r a k i)) = 3 := by
 rcases w7 hmin hf hk hka hk42 i with h3 | h4
 · exact h3
 · exfalso
   obtain ⟨_, hs1, hs2, _, _⟩ := w4 hr hf hk hka hk42 i h4
   omega
private lemma Y1 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
   (hsi : z0 r a k i = 3)
   (hcyc : (Fp r).SameCycle (z5 r a k i).symm (z5 r a k j).symm) :
   i = j := by
 have hk0 : 0 < k := by omega
 have hp1 : Fp r (z5 r a k i).symm = z2 r a k i := by
   simp [z7, z2]
 have hp2 : Fp r (Fp r (z5 r a k i).symm) =
     (r.symm (z5 r a k i).symm).symm := (u0 r hsi).2
 have hsm1 : Fz r (Fp r (z5 r a k i).symm).symm < k := by
   rw [hp1, w2 hr hmin hf hk hka hk42 i]
   have := m7 hr hmin hf hk hka hk42 (i - 1)
   omega
 have hsm2 : Fz r (Fp r (Fp r (z5 r a k i).symm)).symm < k := by
   rw [hp2, symm_symm]
   have h1 : (z5 r a k i).symm = (z5 r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
   rw [h1]
   rcases w7 hmin hf hk hka hk42 (i + 1) with h3 | h4
   · rw [(w6 hr hmin hf hk hka hk42 (i + 1)).1 h3, v2 hka (i + 1)]
     have := m7 hr hmin hf hk hka hk42 (i + 1)
     omega
   · rw [(w6 hr hmin hf hk hka hk42 (i + 1)).2 h4]
     obtain ⟨_, _, _, hsm, _⟩ := w4 hr hf hk hka hk42 (i + 1) h4
     omega
 have hl2 : k ≤ Fz r (z5 r a k j).symm.symm := by
   rw [symm_symm, w0 hka j]
 have heq := V8 hcyc hsi hl2 hsm1 hsm2
 have heq' : z5 r a k i = z5 r a k j := by
   have := congrArg SimpleGraph.Dart.symm heq
   simpa using this
 exact U8 hka hk0 heq'
private lemma g4 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hka : Fz r a = k) (hk0 : 0 < k) (i : ZMod k) :
   z2 r a k i ≠ z5 r a k i ∧
   z2 r a k i ≠ (z5 r a k (i - 1)).symm := by
 classical
 have h1 : (z5 r a k (i - 1)).symm.fst = w1 r a k i := by
   rw [← g3 r hr, v1 hka hk0 i]; rfl
 have ⟨_, hinj, _⟩ := v8 r hr (z5 r a k (i - 1)).symm
 rw [h1] at hinj
 have hm : 3 ≤ Nat.card (G.neighborSet (w1 r a k i)) := hmin _
 constructor
 · intro heq
   have h2 : r^[2] (z5 r a k (i - 1)).symm = r^[1] (z5 r a k (i - 1)).symm := by
     simp only [iterate_succ, iterate_zero,
       Function.comp_apply, id_eq, v1 hka hk0 i]
     exact heq
   have := hinj 2 1 (by omega) (by omega) h2
   omega
 · intro heq
   have h2 : r^[2] (z5 r a k (i - 1)).symm = r^[0] (z5 r a k (i - 1)).symm := by
     simp only [iterate_succ, iterate_zero,
       Function.comp_apply, id_eq, v1 hka hk0 i]
     exact heq
   have := hinj 2 0 (by omega) (by omega) h2
   omega
private lemma K7 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
   (x : G.Dart) (hx : x.fst = w1 r a k j)
   (hx_sz : Fz r x < k) (hxs_sz : Fz r x.symm < k) :
   (Nat.card (G.neighborSet (w1 r a k j)) = 3 ∧ x = z2 r a k j) ∨
   (Nat.card (G.neighborSet (w1 r a k j)) = 4 ∧ (x = z2 r a k j ∨ x = y8 r a k j)) := by
 classical
 have h1 : (z5 r a k (j - 1)).symm.fst = w1 r a k j := by
   rw [← g3 r hr, v1 hka (by omega) j]; rfl
 have ⟨_, _, hfilt⟩ := v8 r hr (z5 r a k (j - 1)).symm
 have hxmem : x ∈ univ.filter (fun e : G.Dart => e.fst = (z5 r a k (j - 1)).symm.fst) :=
   mem_filter.mpr ⟨mem_univ x, hx.trans h1.symm⟩
 rw [hfilt] at hxmem
 simp only [Finset.mem_image, Finset.mem_range] at hxmem
 obtain ⟨t, ht, rfl⟩ := hxmem
 rw [h1] at ht
 rcases w7 hmin hf hk hka hk42 j with h3 | h4
 · rw [h3] at ht
   interval_cases t
   · exfalso
     simp only [iterate_zero, id_eq, symm_symm, w0 hka] at hxs_sz
     omega
   · exfalso
     simp only [Function.iterate_one, v1 hka (by omega) j, w0 hka] at hx_sz
     omega
   · left
     refine ⟨h3, ?_⟩
     simp [iterate_succ, v1 hka (by omega) j, z2]
 · rw [h4] at ht
   interval_cases t
   · exfalso
     simp only [iterate_zero, id_eq, symm_symm, w0 hka] at hxs_sz
     omega
   · exfalso
     simp only [Function.iterate_one, v1 hka (by omega) j, w0 hka] at hx_sz
     omega
   · right
     refine ⟨h4, Or.inl ?_⟩
     simp [iterate_succ, v1 hka (by omega) j, z2]
   · right
     refine ⟨h4, Or.inr ?_⟩
     simp [iterate_succ, v1 hka (by omega) j, y8]
private lemma j8 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
   (hsi : z0 r a k i = 3)
   (hdegj : Nat.card (G.neighborSet (w1 r a k j)) = 3)
   (heq : (z2 r a k i).symm = z2 r a k j) : False := by
 have hk0 : 0 < k := by omega
 have h3 := (u0 r hsi).1
 have hp1 : Fp r (z5 r a k i).symm = z2 r a k i := by
   simp [z7, z2]
 have hp2 : Fp r (z2 r a k i) = (z5 r a k (j - 1)).symm := by
   rw [z7, heq]
   exact (u2 hr hf hk hka hk42 j hdegj).1
 rw [hp1, hp2, z7, symm_symm] at h3
 have hfst : w1 r a k (j - 1) = w1 r a k (i + 1) := by
   have hf1 := congrArg (fun d : G.Dart => d.fst) h3
   rw [g3 r hr] at hf1
   have hf2 : (z5 r a k i).symm.fst = w1 r a k (i + 1) := g6 hr hka hk0 i
   exact hf1.trans hf2
 have hij : j - 1 = i + 1 := j4 hr hmin hf hk hka hk42 hfst
 rw [hij] at h3
 have hne := (g4 hr hmin hka hk0 (i + 1)).2
 rw [add_sub_cancel_right] at hne
 exact hne h3
private lemma W3 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
   (hsi : z0 r a k (i - 1) = 3)
   (hdegi : Nat.card (G.neighborSet (w1 r a k i)) = 3)
   (heq : (z2 r a k i).symm = z2 r a k j) : False := by
 have hk0 : 0 < k := by omega
 have h3 := (u0 r hsi).1
 have hp1 : Fp r (z5 r a k (i - 1)).symm = z2 r a k (i - 1) := by
   simp [z7, z2]
 have hp3 : (Fp r).symm (z5 r a k (i - 1)).symm = (z2 r a k i).symm := by
   rw [Z2, (w6 hr hmin hf hk hka hk42 i).1 hdegi]
 have hp2 : Fp r (z2 r a k (i - 1)) = (z2 r a k i).symm := by
   apply (Fp r).injective
   rw [← hp1, h3, ← hp3, apply_symm_apply]
 rw [heq, z7, z2] at hp2
 have hsym : (z2 r a k (i - 1)).symm = z5 r a k j := r.injective hp2
 have hfst : w1 r a k (i - 1) = w1 r a k (j + 1) := by
   have := congrArg (fun d : G.Dart => d.snd) hsym
   change (z2 r a k (i - 1)).fst = (z5 r a k j).snd at this
   rw [y4 hr, g6 hr hka hk0] at this
   exact this
 have hij : i - 1 = j + 1 := j4 hr hmin hf hk hka hk42 hfst
 have hbad : z2 r a k (j + 1) = (z5 r a k j).symm := by
   rw [← hij]
   have := congrArg SimpleGraph.Dart.symm hsym
   simpa using this
 have hne := (g4 hr hmin hka hk0 (j + 1)).2
 rw [add_sub_cancel_right] at hne
 exact hne hbad
private lemma V1 (k : ℕ) (hk0 : 0 < k) (i j : ZMod k) :
   ∃ t : ℕ, i + (t : ZMod k) = j - (t : ZMod k) ∨
     i + (t : ZMod k) + 1 = j - (t : ZMod k) := by
 have : NeZero k := ⟨by omega⟩
 let m := (j - i).val
 refine ⟨m / 2, ?_⟩
 have hm : ((m : ℕ) : ZMod k) = j - i := natCast_zmod_val (j - i)
 by_cases hev : m % 2 = 0
 · left
   have h2 : 2 * (m / 2) = m := by omega
   have h2z : ((m / 2 : ℕ) : ZMod k) + ((m / 2 : ℕ) : ZMod k) = j - i := by
     rw [← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, h2, hm]
   linear_combination h2z
 · right
   have h2 : 2 * (m / 2) + 1 = m := by omega
   have h2z : ((m / 2 : ℕ) : ZMod k) + ((m / 2 : ℕ) : ZMod k) + 1 = j - i := by
     rw [← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add, h2, hm]
   linear_combination h2z
private lemma b3 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
   (hsi : z0 r a k i = 4)
   (hdegj : Nat.card (G.neighborSet (w1 r a k j)) = 3)
   (heq : (z2 r a k i).symm = z2 r a k j) :
   z0 r a k (i + 1) = 4 ∧
   Nat.card (G.neighborSet (w1 r a k (j - 1))) = 3 ∧
   (z2 r a k (i + 1)).symm = z2 r a k (j - 1) := by
 have hk0 : 0 < k := by omega
 have h4 := U1 r hsi
 have hp1 : Fp r (z5 r a k i).symm = z2 r a k i := by
   simp [z7, z2]
 have hp2 : Fp r (z2 r a k i) = (z5 r a k (j - 1)).symm := by
   rw [z7, heq]
   exact (u2 hr hf hk hka hk42 j hdegj).1
 have hp3 : Fp r (z5 r a k (j - 1)).symm = z2 r a k (j - 1) := by
   simp [z7, z2]
 have hdegi1 : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 3 := by
   apply u8 hr hmin hf hk hka hk42 (i + 1)
   right; rw [add_sub_cancel_right]; omega
 have hrinv : r.symm (z5 r a k i).symm = z2 r a k (i + 1) := by
   have h1 : (z5 r a k i).symm = (z5 r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
   rw [h1]
   exact (w6 hr hmin hf hk hka hk42 (i + 1)).1 hdegi1
 have hnext : (z2 r a k (i + 1)).symm = z2 r a k (j - 1) := by
   have := h4.2
   rw [hp1, hp2, hp3, hrinv] at this
   exact this.symm
 have hsj1 : z0 r a k (j - 1) = 4 := by
   have hcyc : (Fp r).SameCycle (z5 r a k i).symm (z5 r a k (j - 1)).symm := by
     refine ⟨2, ?_⟩
     change Fp r (Fp r (z5 r a k i).symm) = (z5 r a k (j - 1)).symm
     rw [hp1, hp2]
   rw [z0, ← q6 r hcyc]; exact hsi
 have hdegj1 : Nat.card (G.neighborSet (w1 r a k (j - 1))) = 3 := by
   apply u8 hr hmin hf hk hka hk42 (j - 1)
   left; omega
 have hsi1 : z0 r a k (i + 1) = 4 := by
   obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 (i + 1) hdegi1
   rw [add_sub_cancel_right] at hcases
   rcases hcases with ⟨h, _⟩ | ⟨h3, _⟩ | ⟨_, h4'⟩
   · omega
   · exfalso
     exact j8 hr hmin hf hk hka hk42 (i + 1) (j - 1) h3 hdegj1 hnext
   · exact h4'
 exact ⟨hsi1, hdegj1, hnext⟩
private lemma a8 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
   (hdegi : Nat.card (G.neighborSet (w1 r a k i)) = 4)
   (hdegj : Nat.card (G.neighborSet (w1 r a k j)) = 4)
   (heq : (z2 r a k i).symm = z2 r a k j) :
   Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4 ∧
   Nat.card (G.neighborSet (w1 r a k (j - 1))) = 4 ∧
   (z2 r a k (i + 1)).symm = z2 r a k (j - 1) := by
 have hk0 : 0 < k := by omega
 have hsi : z0 r a k i = 3 := (w4 hr hf hk hka hk42 i hdegi).2.2.1
 have h3i := (u0 r hsi).2
 have hp1 : Fp r (z5 r a k i).symm = z2 r a k i := by
   simp [z7, z2]
 have hp2 : Fp r (z2 r a k i) = y8 r a k j := by
   rw [z7, heq]; rfl
 rw [hp1, hp2] at h3i
 have hsj1 : z0 r a k (j - 1) = 3 := (w4 hr hf hk hka hk42 j hdegj).2.1
 have hdegi1 : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4 := by
   rcases w7 hmin hf hk hka hk42 (i + 1) with h3 | h4
   · exfalso
     have hrinv : r.symm (z5 r a k i).symm = z2 r a k (i + 1) := by
       have h1 : (z5 r a k i).symm = (z5 r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
       rw [h1]; exact (w6 hr hmin hf hk hka hk42 (i + 1)).1 h3
     rw [hrinv] at h3i
     have hsym : (y8 r a k j).symm = z2 r a k (i + 1) := by
       have := congrArg SimpleGraph.Dart.symm h3i; simpa using this
     have hmid_cyc : (Fp r).SameCycle (z5 r a k (j - 1)).symm (y8 r a k j).symm := by
       refine ⟨2, ?_⟩
       change Fp r (Fp r (z5 r a k (j - 1)).symm) = (y8 r a k j).symm
       rw [(u0 r hsj1).2,
         (w6 hr hmin hf hk hka hk42 j).2 hdegj]
     have hout_cyc : (Fp r).SameCycle (z5 r a k (i + 1)).symm (z2 r a k (i + 1)) := by
       refine ⟨1, ?_⟩; simp [z7, z2]
     rw [← hsym] at hout_cyc
     have hsame : (Fp r).SameCycle (z5 r a k (j - 1)).symm (z5 r a k (i + 1)).symm :=
       hmid_cyc.trans hout_cyc.symm
     have heq_idx : j - 1 = i + 1 := Y1 hr hmin hf hk hka hk42 (j - 1) (i + 1) hsj1 hsame
     have hmid_eq : y8 r a k j = (z5 r a k (j - 1)).symm := by
       apply l9
       · rw [k1 hr]
         have : (z5 r a k (j - 1)).symm.fst = w1 r a k j := by
           rw [← g3 r hr, v1 hka hk0 j]; rfl
         exact this.symm
       · have hsnd : (y8 r a k j).snd = w1 r a k (i + 1) := by
           have := congrArg (fun d : G.Dart => d.fst) hsym
           simpa [y4 hr] using this
         rw [hsnd, ← heq_idx]; rfl
     have hrm := (w4 hr hf hk hka hk42 j hdegj).1
     rw [hmid_eq, v1 hka hk0 j] at hrm
     have h1' : (z5 r a k (j - 1)).symm = z5 r a k j := hrm.symm
     have hfst' := congrArg (fun d : G.Dart => d.snd) h1'
     have hsnd1 : (z5 r a k (j - 1)).symm.snd = w1 r a k (j - 1) := rfl
     rw [hsnd1, g6 hr hka hk0 j] at hfst'
     have hji := j4 hr hmin hf hk hka hk42 hfst'
     have h2 : (2 : ZMod k) = 0 := by linear_combination -hji
     have : NeZero k := ⟨by omega⟩
     have hv : ((2 : ℕ) : ZMod k).val = (0 : ZMod k).val := congrArg ZMod.val (by simpa using h2)
     rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
   · exact h4
 have hrinv : r.symm (z5 r a k i).symm = y8 r a k (i + 1) := by
   have h1 : (z5 r a k i).symm = (z5 r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
   rw [h1]; exact (w6 hr hmin hf hk hka hk42 (i + 1)).2 hdegi1
 rw [hrinv] at h3i
 have h3j := (u0 r hsj1).2
 have hpj1 : Fp r (z5 r a k (j - 1)).symm = z2 r a k (j - 1) := by
   simp [z7, z2]
 rw [hpj1, (w6 hr hmin hf hk hka hk42 j).2 hdegj] at h3j
 have hnext : (z2 r a k (i + 1)).symm = z2 r a k (j - 1) := by
   have h1 : Fp r (z2 r a k (j - 1)) = (y8 r a k j).symm := h3j
   rw [h3i, symm_symm, z7, y8] at h1
   have h2 : (z2 r a k (j - 1)).symm = z2 r a k (i + 1) := r.injective h1
   have := congrArg SimpleGraph.Dart.symm h2
   simpa using this.symm
 have hdegj1 : Nat.card (G.neighborSet (w1 r a k (j - 1))) = 4 := by
   rcases w7 hmin hf hk hka hk42 (j - 1) with h3 | h4
   · exfalso
     have hsi1 : z0 r a k (i + 1) = 3 := (w4 hr hf hk hka hk42 (i + 1) hdegi1).2.2.1
     exact j8 hr hmin hf hk hka hk42 (i + 1) (j - 1) hsi1 h3 hnext
   · exact h4
 exact ⟨hdegi1, hdegj1, hnext⟩
private lemma z6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k) :
   (z2 r a k i).snd ∉ Set.range (w1 r a k) := by
 have hk0 : 0 < k := by omega
 rintro ⟨j, hj⟩
 have hfst : (z2 r a k i).symm.fst = w1 r a k j := hj.symm
 have hsz1 : Fz r (z2 r a k i).symm < k := by
   rw [w2 hr hmin hf hk hka hk42 i]
   have := m7 hr hmin hf hk hka hk42 (i - 1); omega
 have hsz2 : Fz r (z2 r a k i).symm.symm < k := by
   rw [symm_symm, v2 hka i]
   have := m7 hr hmin hf hk hka hk42 i; omega
 rcases K7 hr hmin hf hk hka hk42 j (z2 r a k i).symm hfst hsz1 hsz2 with
   ⟨hdegj, heq⟩ | ⟨hdegj, heq | heq⟩
 ·
   rcases w7 hmin hf hk hka hk42 i with hdegi | hdegi
   · obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 i hdegi
     rcases hcases with ⟨hprev3, _⟩ | ⟨hcurr3, _⟩ | ⟨_, hcurr4⟩
     · exact W3 hr hmin hf hk hka hk42 i j hprev3 hdegi heq
     · exact j8 hr hmin hf hk hka hk42 i j hcurr3 hdegj heq
     ·
       have hind : ∀ t : ℕ, z0 r a k (i + t) = 4 ∧
           Nat.card (G.neighborSet (w1 r a k (j - t))) = 3 ∧
           (z2 r a k (i + t)).symm = z2 r a k (j - t) := by
         intro t
         induction t with
         | zero => simpa using ⟨hcurr4, hdegj, heq⟩
         | succ t ih =>
           have hstep := b3 hr hmin hf hk hka hk42 (i + t) (j - t) ih.1 ih.2.1 ih.2.2
           simpa [Nat.cast_add, add_assoc, sub_sub] using hstep
       obtain ⟨t, ht | ht⟩ := V1 k hk0 i j
       · have h1 := (hind t).2.2
         rw [← ht] at h1
         have hloop : (z2 r a k (i + (t : ZMod k))).fst = (z2 r a k (i + (t : ZMod k))).snd := by
           have := congrArg (fun d : G.Dart => d.fst) h1
           exact this.symm
         exact G.loopless.irrefl _ (hloop ▸ (z2 r a k (i + (t : ZMod k))).adj)
       · have h1 := (hind t).2.2
         rw [← ht] at h1
         have hpar : z2 r a k (i + (t : ZMod k)) = z5 r a k (i + (t : ZMod k)) := by
           apply l9
           · exact y4 hr (i + (t : ZMod k))
           · have := congrArg (fun d : G.Dart => d.fst) h1
             change (z2 r a k (i + (t : ZMod k))).snd = (z2 r a k (i + (t : ZMod k) + 1)).fst at this
             rw [y4 hr] at this
             rw [this, g6 hr hka hk0 (i + (t : ZMod k))]
         exact (g4 hr hmin hka hk0 (i + (t : ZMod k))).1 hpar
   · have hsi : z0 r a k i = 3 := (w4 hr hf hk hka hk42 i hdegi).2.2.1
     exact j8 hr hmin hf hk hka hk42 i j hsi hdegj heq
 ·
   rcases w7 hmin hf hk hka hk42 i with hdegi | hdegi
   · have hsj : z0 r a k j = 3 := (w4 hr hf hk hka hk42 j hdegj).2.2.1
     have heq' : (z2 r a k j).symm = z2 r a k i := by
       have := congrArg SimpleGraph.Dart.symm heq; simpa using this.symm
     exact j8 hr hmin hf hk hka hk42 j i hsj hdegi heq'
   ·
     have hind : ∀ t : ℕ, Nat.card (G.neighborSet (w1 r a k (i + t))) = 4 ∧
         Nat.card (G.neighborSet (w1 r a k (j - t))) = 4 ∧
         (z2 r a k (i + t)).symm = z2 r a k (j - t) := by
       intro t
       induction t with
       | zero => simpa using ⟨hdegi, hdegj, heq⟩
       | succ t ih =>
         have hstep := a8 hr hmin hf hk hka hk42 (i + t) (j - t) ih.1 ih.2.1 ih.2.2
         simpa [Nat.cast_add, add_assoc, sub_sub] using hstep
     obtain ⟨t, ht | ht⟩ := V1 k hk0 i j
     · have h1 := (hind t).2.2
       rw [← ht] at h1
       have hloop : (z2 r a k (i + (t : ZMod k))).fst = (z2 r a k (i + (t : ZMod k))).snd := by
         have := congrArg (fun d : G.Dart => d.fst) h1
         exact this.symm
       exact G.loopless.irrefl _ (hloop ▸ (z2 r a k (i + (t : ZMod k))).adj)
     · have h1 := (hind t).2.2
       rw [← ht] at h1
       have hpar : z2 r a k (i + (t : ZMod k)) = z5 r a k (i + (t : ZMod k)) := by
         apply l9
         · exact y4 hr (i + (t : ZMod k))
         · have := congrArg (fun d : G.Dart => d.fst) h1
           change (z2 r a k (i + (t : ZMod k))).snd = (z2 r a k (i + (t : ZMod k) + 1)).fst at this
           rw [y4 hr] at this
           rw [this, g6 hr hka hk0 (i + (t : ZMod k))]
       exact (g4 hr hmin hka hk0 (i + (t : ZMod k))).1 hpar
 ·
   have hsj1 : z0 r a k (j - 1) = 3 := (w4 hr hf hk hka hk42 j hdegj).2.1
   have hmid_cyc : (Fp r).SameCycle (z5 r a k (j - 1)).symm (y8 r a k j).symm := by
     refine ⟨2, ?_⟩
     change Fp r (Fp r (z5 r a k (j - 1)).symm) = (y8 r a k j).symm
     rw [(u0 r hsj1).2,
       (w6 hr hmin hf hk hka hk42 j).2 hdegj]
   have hsym : (y8 r a k j).symm = z2 r a k i := by
     have := congrArg SimpleGraph.Dart.symm heq; simpa using this.symm
   have hout_cyc : (Fp r).SameCycle (z5 r a k i).symm (z2 r a k i) := by
     refine ⟨1, ?_⟩; simp [z7, z2]
   rw [← hsym] at hout_cyc
   have hsame : (Fp r).SameCycle (z5 r a k (j - 1)).symm (z5 r a k i).symm :=
     hmid_cyc.trans hout_cyc.symm
   have heq_idx : j - 1 = i := Y1 hr hmin hf hk hka hk42 (j - 1) i hsj1 hsame
   have hpar : z2 r a k i = z5 r a k i := by
     apply l9
     · exact y4 hr i
     · have hf1 := congrArg (fun d : G.Dart => d.fst) heq
       change (z2 r a k i).snd = (y8 r a k j).fst at hf1
       rw [k1 hr] at hf1
       rw [hf1, ← heq_idx, g6 hr hka hk0 (j - 1), sub_add_cancel]
   exact (g4 hr hmin hka hk0 i).1 hpar
private lemma v3 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hdegi : Nat.card (G.neighborSet (w1 r a k i)) = 4) :
   Fp r (z2 r a k (i - 1)) = (y8 r a k i).symm ∧
   (y8 r a k i).snd = (z2 r a k (i - 1)).snd := by
 have hs1 : z0 r a k (i - 1) = 3 := (w4 hr hf hk hka hk42 i hdegi).2.1
 have h3 := (u0 r hs1).2
 have hp1 : Fp r (z5 r a k (i - 1)).symm = z2 r a k (i - 1) := by
   simp [z7, z2]
 rw [hp1, (w6 hr hmin hf hk hka hk42 i).2 hdegi] at h3
 refine ⟨h3, ?_⟩
 have hfst := congrArg (fun d : G.Dart => d.fst) h3
 rw [k0 r hr] at hfst
 exact hfst.symm
end GiantFace
section UniformAndRuns
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : EP G.Dart} {a : G.Dart} {k : ℕ}
private def w8 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
 Fp r (z2 r a k i)
private def y7 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : G.Dart :=
 Fp r (y8 r a k i)
private lemma j6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hsi : z0 r a k i = 4) :
   Fz r (w8 r a k i) = 4 ∧
   (w8 r a k i).fst = (z2 r a k i).snd ∧
   (w8 r a k i).snd = (z2 r a k (i + 1)).snd ∧
   r (z2 r a k i).symm = w8 r a k i ∧
   r (w8 r a k i).symm = (z2 r a k (i + 1)).symm ∧
   Fz r (z2 r a k (i + 1)).symm = 4 := by
 have h4 := (U1 r hsi).2
 have hp1 : Fp r (z5 r a k i).symm = z2 r a k i := by
   simp [z7, z2]
 have hdegi1 : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 3 := by
   apply u8 hr hmin hf hk hka hk42 (i + 1)
   right; rw [add_sub_cancel_right]; omega
 have hrinv : r.symm (z5 r a k i).symm = z2 r a k (i + 1) := by
   have h1 : (z5 r a k i).symm = (z5 r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
   rw [h1]; exact (w6 hr hmin hf hk hka hk42 (i + 1)).1 hdegi1
 rw [hp1, hrinv] at h4
 have hnext : Fp r (w8 r a k i) = (z2 r a k (i + 1)).symm := h4
 have hsz_q : Fz r (w8 r a k i) = 4 := by
   rw [w8, w5, v2 hka i, hsi]
 have hsz_o1 : Fz r (z2 r a k (i + 1)).symm = 4 := by
   rw [← hnext, w5, hsz_q]
 have hfst : (w8 r a k i).fst = (z2 r a k i).snd := by
   rw [w8, k0 r hr]
 have hsnd : (w8 r a k i).snd = (z2 r a k (i + 1)).snd := by
   have := congrArg (fun d : G.Dart => d.fst) hnext
   rw [k0 r hr] at this
   exact this
 exact ⟨hsz_q, hfst, hsnd, rfl, hnext, hsz_o1⟩
private lemma W6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hs1 : z0 r a k (i - 1) = 4) (hs2 : z0 r a k i = 4) :
   let u := (z2 r a k i).snd
   (Nat.card (G.neighborSet u) = 3 ∨ Nat.card (G.neighborSet u) = 4) ∧
   (Nat.card (G.neighborSet u) = 3 →
     r (w8 r a k i) = (w8 r a k (i - 1)).symm ∧
     Fz r (w8 r a k i).symm = Fz r (w8 r a k (i - 1)).symm ∧
     Kv r u = (Fz r (w8 r a k (i - 1)).symm : ℚ)⁻¹) ∧
   (Nat.card (G.neighborSet u) = 4 →
     Fz r (w8 r a k i).symm ≤ 5 ∧
     (1 / 30 : ℚ) ≤ Kv r u) := by
 intro u
 have hq1 := j6 hr hmin hf hk hka hk42 (i - 1) hs1
 have hq2 := j6 hr hmin hf hk hka hk42 i hs2
 rw [sub_add_cancel] at hq1
 have hfst_o : (z2 r a k i).symm.fst = u := rfl
 have hfst_q : (w8 r a k i).fst = u := hq2.2.1
 have hne_oq : (z2 r a k i).symm ≠ w8 r a k i := by
   intro heq
   have := congrArg (fun d : G.Dart => d.snd) heq
   change (z2 r a k i).fst = (w8 r a k i).snd at this
   rw [y4 hr, hq2.2.2.1] at this
   exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
 have hdeg_le4 : Nat.card (G.neighborSet u) ≤ 4 :=
   q4 r hf hk u (z2 r a k i).symm (w8 r a k i)
     hfst_o hfst_q hne_oq hq1.2.2.2.2.2 hq2.1
 have hdeg_ge3 : 3 ≤ Nat.card (G.neighborSet u) := hmin u
 have hdeg34 : Nat.card (G.neighborSet u) = 3 ∨ Nat.card (G.neighborSet u) = 4 := by omega
 have hfst_p : (w8 r a k (i - 1)).symm.fst = u := by
   change (w8 r a k (i - 1)).snd = u; exact hq1.2.2.1
 have hr1 : r (w8 r a k (i - 1)).symm = (z2 r a k i).symm := hq1.2.2.2.2.1
 have hr2 : r (z2 r a k i).symm = w8 r a k i := hq2.2.2.2.1
 refine ⟨hdeg34, ?_, ?_⟩
 · intro hdeg3
   have hdeg3' : Nat.card (G.neighborSet (w8 r a k (i - 1)).symm.fst) = 3 := by
     rw [hfst_p]; exact hdeg3
   obtain ⟨hper, _, _, _, hcurv⟩ := w3 r hr (w8 r a k (i - 1)).symm hdeg3'
   rw [hr1, hr2] at hper hcurv
   rw [hfst_p, hq1.2.2.2.2.2, hq2.1] at hcurv
   have hfs : Fz r (w8 r a k i).symm = Fz r (w8 r a k (i - 1)).symm := by
     rw [← y3, hper]
   refine ⟨hper, hfs, ?_⟩
   rw [hcurv]; norm_num; ring
 · intro hdeg4
   have hdeg4' : Nat.card (G.neighborSet (w8 r a k (i - 1)).symm.fst) = 4 := by
     rw [hfst_p]; exact hdeg4
   obtain ⟨_, _, hcurv⟩ := u1 r hr (w8 r a k (i - 1)).symm hdeg4'
   rw [hr1, hr2, hfst_p, hq1.2.2.2.2.2, hq2.1] at hcurv
   have hcurv' : Kv r u = -1 / 2 + (Fz r (w8 r a k (i - 1)).symm : ℚ)⁻¹ +
       (Fz r (w8 r a k i).symm : ℚ)⁻¹ := by
     rw [hcurv, y3]; ring
   set f1 := Fz r (w8 r a k (i - 1)).symm
   set f2 := Fz r (w8 r a k i).symm
   have hf1 : 3 ≤ f1 := hf _
   have hf2 : 3 ≤ f2 := hf _
   have hi1 : (f1 : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
   have hi2 : (f2 : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
   have hpos := hk u
   have hf2_le5 : f2 ≤ 5 := by
     by_contra hgt
     have h6 : (6 : ℚ) ≤ f2 := by exact_mod_cast (show 6 ≤ f2 by omega)
     have : (f2 : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) h6
     linarith
   have hf1_le5 : f1 ≤ 5 := by
     by_contra hgt
     have h6 : (6 : ℚ) ≤ f1 := by exact_mod_cast (show 6 ≤ f1 by omega)
     have : (f1 : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) h6
     linarith
   refine ⟨hf2_le5, ?_⟩
   interval_cases f1 <;> interval_cases f2 <;> norm_num at hcurv' hpos ⊢ <;> linarith
private lemma K5 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hs1 : z0 r a k (i - 1) = 4) (hs2 : z0 r a k i = 4)
   (hb : Fz r (w8 r a k (i - 1)).symm ≤ 11) :
   Fz r (w8 r a k i).symm ≤ 11 ∧
   (1 / 30 : ℚ) ≤ Kv r (z2 r a k i).snd := by
 obtain ⟨h34, h3, h4⟩ := W6 hr hmin hf hk hka hk42 i hs1 hs2
 rcases h34 with hd3 | hd4
 · obtain ⟨_, hfs, hcurv⟩ := h3 hd3
   refine ⟨by omega, ?_⟩
   rw [hcurv]
   have hpos : (0 : ℚ) < Fz r (w8 r a k (i - 1)).symm := by
     exact_mod_cast (show 0 < Fz r (w8 r a k (i - 1)).symm by have := hf (w8 r a k (i - 1)).symm; omega)
   have hle11 : (Fz r (w8 r a k (i - 1)).symm : ℚ) ≤ 11 := by exact_mod_cast hb
   have h1 : (1 / 11 : ℚ) ≤ (Fz r (w8 r a k (i - 1)).symm : ℚ)⁻¹ := by
     rw [one_div]; exact inv_anti₀ hpos hle11
   linarith
 · obtain ⟨hle5, hcurv⟩ := h4 hd4
   exact ⟨by omega, hcurv⟩
private lemma c5 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hs1 : z0 r a k (i - 1) = 3) (hs2 : z0 r a k i = 4) :
   Fz r (w8 r a k i).symm ≤ 11 := by
 have hk0 : 0 < k := by omega
 have hdegi : Nat.card (G.neighborSet (w1 r a k i)) = 3 :=
   u8 hr hmin hf hk hka hk42 i (Or.inl (by omega))
 have hq := j6 hr hmin hf hk hka hk42 i hs2
 let g := z2 r a k (i - 1)
 have h3 := (u0 r hs1).2
 have hp1 : Fp r (z5 r a k (i - 1)).symm = g := by
   simp [z7, g, z2]
 rw [hp1, (w6 hr hmin hf hk hka hk42 i).1 hdegi] at h3
 have hr1 : r g.symm = (z2 r a k i).symm := h3
 have hr2 : r (z2 r a k i).symm = w8 r a k i := hq.2.2.2.1
 let u := (z2 r a k i).snd
 have hfst_g : g.symm.fst = u := by
   rw [← g3 r hr, hr1]; rfl
 have hsz_o : Fz r (z2 r a k i).symm = 3 := by
   rw [w2 hr hmin hf hk hka hk42 i, hs1]
 have hsz_g : Fz r g.symm ≤ 6 := by
   rw [← y3]
   apply g8 hr hmin hf hk hka hk42 (i - 1) (r g)
   · rw [g3 r hr, y4 hr]
   · intro heq
     have h1 : g = (z5 r a k (i - 1 - 1)).symm := by
       apply r.injective
       rw [heq, v1 hka hk0 (i - 1)]
     exact (g4 hr hmin hka hk0 (i - 1)).2 h1
 have hdeg_le5 : Nat.card (G.neighborSet u) ≤ 5 := k7 r hf hk u
 have hdeg_ge3 : 3 ≤ Nat.card (G.neighborSet u) := hmin u
 have hdeg_cases : Nat.card (G.neighborSet u) = 3 ∨
     Nat.card (G.neighborSet u) = 4 ∨ Nat.card (G.neighborSet u) = 5 := by omega
 rcases hdeg_cases with hd3 | hd4 | hd5
 · have hd3' : Nat.card (G.neighborSet g.symm.fst) = 3 := by rw [hfst_g]; exact hd3
   obtain ⟨hper, _, _, _, _⟩ := w3 r hr g.symm hd3'
   rw [hr1, hr2] at hper
   rw [← y3, hper]; omega
 · have hd4' : Nat.card (G.neighborSet g.symm.fst) = 4 := by rw [hfst_g]; exact hd4
   obtain ⟨_, _, hcurv⟩ := u1 r hr g.symm hd4'
   rw [hr1, hr2, hfst_g, hsz_o, hq.1, y3] at hcurv
   have hi_g : (Fz r g.symm : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
   have hpos := hk u
   by_contra hgt
   have h12 : (12 : ℚ) ≤ Fz r (w8 r a k i).symm := by
     exact_mod_cast (show 12 ≤ Fz r (w8 r a k i).symm by omega)
   have hi_b : (Fz r (w8 r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
     rw [one_div]; exact inv_anti₀ (by norm_num) h12
   linarith
 · have hd5' : Nat.card (G.neighborSet g.symm.fst) = 5 := by rw [hfst_g]; exact hd5
   obtain ⟨_, _, hcurv⟩ := m4 r hr g.symm hd5'
   rw [hr1, hr2, hfst_g, hsz_o, hq.1, y3] at hcurv
   have hi_g : (Fz r g.symm : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
   have hi_x : (Fz r (r (r (w8 r a k i))) : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
   have hpos := hk u
   by_contra hgt
   have h12 : (12 : ℚ) ≤ Fz r (w8 r a k i).symm := by
     exact_mod_cast (show 12 ≤ Fz r (w8 r a k i).symm by omega)
   have hi_b : (Fz r (w8 r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
     rw [one_div]; exact inv_anti₀ (by norm_num) h12
   linarith
private lemma l6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) {i j : ZMod k} (hne : i ≠ j)
   (hi1 : z0 r a k (i - 1) = 4) (hi2 : z0 r a k i = 4)
   (hj1 : z0 r a k (j - 1) = 4) (hj2 : z0 r a k j = 4) :
   (z2 r a k i).snd ≠ (z2 r a k j).snd := by
 classical
 intro heq
 have hqi1 := j6 hr hmin hf hk hka hk42 (i - 1) hi1
 have hqi2 := j6 hr hmin hf hk hka hk42 i hi2
 have hqj1 := j6 hr hmin hf hk hka hk42 (j - 1) hj1
 have hqj2 := j6 hr hmin hf hk hka hk42 j hj2
 rw [sub_add_cancel] at hqi1 hqj1
 let d1 := (z2 r a k i).symm
 let d2 := w8 r a k i
 let d3 := (z2 r a k j).symm
 let d4 := w8 r a k j
 have h13 : d1 ≠ d3 := by
   intro h
   have := congrArg (fun d : G.Dart => d.snd) h
   change (z2 r a k i).fst = (z2 r a k j).fst at this
   rw [y4 hr, y4 hr] at this
   exact hne (j4 hr hmin hf hk hka hk42 this)
 have h24 : d2 ≠ d4 := fun h => h13 (r.injective (hqi2.2.2.2.1.trans (h.trans hqj2.2.2.2.1.symm)))
 have h12 : d1 ≠ d2 := by
   intro h
   have := congrArg (fun d : G.Dart => d.snd) h
   change (z2 r a k i).fst = (w8 r a k i).snd at this
   rw [y4 hr, hqi2.2.2.1] at this
   exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
 have h14 : d1 ≠ d4 := by
   intro h
   have := congrArg (fun d : G.Dart => d.snd) h
   change (z2 r a k i).fst = (w8 r a k j).snd at this
   rw [y4 hr, hqj2.2.2.1] at this
   exact z6 hr hmin hf hk hka hk42 (j + 1) ⟨i, this⟩
 have h32 : d3 ≠ d2 := by
   intro h
   have := congrArg (fun d : G.Dart => d.snd) h
   change (z2 r a k j).fst = (w8 r a k i).snd at this
   rw [y4 hr, hqi2.2.2.1] at this
   exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨j, this⟩
 have h34 : d3 ≠ d4 := by
   intro h
   have := congrArg (fun d : G.Dart => d.snd) h
   change (z2 r a k j).fst = (w8 r a k j).snd at this
   rw [y4 hr, hqj2.2.2.1] at this
   exact z6 hr hmin hf hk hka hk42 (j + 1) ⟨j, this⟩
 let S : Finset G.Dart := {d1, d2, d3, d4}
 have hcard : S.card = 4 := by
   simp only [S]
   rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
   · simp [h32.symm, h24]
   · simp [h12, h13, h14]
 apply e4 r hf hk (z2 r a k i).snd S hcard
 · intro x hx
   simp only [S, mem_insert, mem_singleton] at hx
   rcases hx with rfl | rfl | rfl | rfl
   · rfl
   · exact hqi2.2.1
   · exact heq.symm
   · exact hqj2.2.1.trans heq.symm
 · intro x hx
   simp only [S, mem_insert, mem_singleton] at hx
   rcases hx with rfl | rfl | rfl | rfl
   · exact hqi1.2.2.2.2.2
   · exact hqi2.1
   · exact hqj1.2.2.2.2.2
   · exact hqj2.1
private lemma j9 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hdegi : Nat.card (G.neighborSet (w1 r a k i)) = 4) :
   Fz r (y7 r a k i) = 3 ∧
   (y7 r a k i).fst = (z2 r a k (i - 1)).snd ∧
   (y7 r a k i).snd = (z2 r a k i).snd ∧
   r (y8 r a k i).symm = y7 r a k i ∧
   r (y7 r a k i).symm = (z2 r a k i).symm ∧
   Fz r (z2 r a k i).symm = 3 := by
 have hsm : Fz r (y8 r a k i) = 3 :=
   (w4 hr hf hk hka hk42 i hdegi).2.2.2.1
 have h3 := (u0 r hsm).2
 have hrinv : r.symm (y8 r a k i) = z2 r a k i := by
   exact symm_apply_apply r (z2 r a k i)
 rw [hrinv] at h3
 have hnext : Fp r (y7 r a k i) = (z2 r a k i).symm := h3
 have hsz_t : Fz r (y7 r a k i) = 3 := by
   rw [y7, w5, hsm]
 have hsz_o : Fz r (z2 r a k i).symm = 3 := by
   rw [← hnext, w5, hsz_t]
 have hfst : (y7 r a k i).fst = (z2 r a k (i - 1)).snd := by
   rw [y7, k0 r hr]
   exact (v3 hr hmin hf hk hka hk42 i hdegi).2
 have hsnd : (y7 r a k i).snd = (z2 r a k i).snd := by
   have := congrArg (fun d : G.Dart => d.fst) hnext
   rw [k0 r hr] at this
   exact this
 exact ⟨hsz_t, hfst, hsnd, rfl, hnext, hsz_o⟩
private lemma W8 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hdi : Nat.card (G.neighborSet (w1 r a k i)) = 4)
   (hdi1 : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4) :
   let w := (z2 r a k i).snd
   (Nat.card (G.neighborSet w) = 3 →
     Fz r (y7 r a k (i + 1)).symm = 3 ∧
     (1 / 30 : ℚ) ≤ Kv r w) ∧
   (Nat.card (G.neighborSet w) = 4 →
     r (y7 r a k (i + 1)) = (y7 r a k i).symm ∧
     Fz r (y7 r a k (i + 1)).symm = Fz r (y7 r a k i).symm ∧
     Kv r w = (Fz r (y7 r a k i).symm : ℚ)⁻¹) ∧
   (Nat.card (G.neighborSet w) = 5 →
     Fz r (y7 r a k (i + 1)).symm ≤ 5 ∧
     (1 / 30 : ℚ) ≤ Kv r w) := by
 intro w
 have ht1 := j9 hr hmin hf hk hka hk42 i hdi
 have ht2 := j9 hr hmin hf hk hka hk42 (i + 1) hdi1
 rw [add_sub_cancel_right] at ht2
 have hmid := v3 hr hmin hf hk hka hk42 (i + 1) hdi1
 rw [add_sub_cancel_right] at hmid
 have hr1 : r (y7 r a k i).symm = (z2 r a k i).symm := ht1.2.2.2.2.1
 have hr2 : r (z2 r a k i).symm = (y8 r a k (i + 1)).symm := hmid.1
 have hr3 : r (y8 r a k (i + 1)).symm = y7 r a k (i + 1) := ht2.2.2.2.1
 have hfst_o : (z2 r a k i).symm.fst = w := rfl
 have hfst_t : (y7 r a k i).symm.fst = w := ht1.2.2.1
 have hsz_o : Fz r (z2 r a k i).symm = 3 := ht1.2.2.2.2.2
 have hsz_m : Fz r (y8 r a k (i + 1)).symm = 3 := by
   rw [← hr2, y3, symm_symm, v2 hka i]
   exact (w4 hr hf hk hka hk42 i hdi).2.2.1
 have hsz_t2 : Fz r (y7 r a k (i + 1)) = 3 := ht2.1
 refine ⟨?_, ?_, ?_⟩
 · intro hd3
   have hd3' : Nat.card (G.neighborSet (z2 r a k i).symm.fst) = 3 := hd3
   obtain ⟨hper, _, _, _, hcurv⟩ := w3 r hr (z2 r a k i).symm hd3'
   rw [hr2, hr3] at hper hcurv
   rw [hfst_o, hsz_o, hsz_m, hsz_t2] at hcurv
   have hsym_eq : (y7 r a k (i + 1)).symm = y7 r a k i := by
     have : (y7 r a k (i + 1)) = (y7 r a k i).symm := r.injective (hper.trans hr1.symm)
     have := congrArg SimpleGraph.Dart.symm this
     simpa using this
   refine ⟨by rw [hsym_eq, ht1.1], ?_⟩
   rw [hcurv]; norm_num
 · intro hd4
   have hd4' : Nat.card (G.neighborSet (y7 r a k i).symm.fst) = 4 := by rw [hfst_t]; exact hd4
   obtain ⟨hper, _, hcurv⟩ := u1 r hr (y7 r a k i).symm hd4'
   rw [hr1, hr2, hr3] at hper hcurv
   rw [hfst_t, hsz_o, hsz_m, hsz_t2] at hcurv
   have hfs : Fz r (y7 r a k (i + 1)).symm = Fz r (y7 r a k i).symm := by
     rw [← y3, hper]
   refine ⟨hper, hfs, ?_⟩
   rw [hcurv]; norm_num; ring
 · intro hd5
   have hd5' : Nat.card (G.neighborSet (y7 r a k i).symm.fst) = 5 := by rw [hfst_t]; exact hd5
   obtain ⟨_, _, hcurv⟩ := m4 r hr (y7 r a k i).symm hd5'
   rw [hr1, hr2, hr3, hfst_t, hsz_o, hsz_m, hsz_t2, y3] at hcurv
   have hcurv' : Kv r w = -1 / 2 + (Fz r (y7 r a k i).symm : ℚ)⁻¹ +
       (Fz r (y7 r a k (i + 1)).symm : ℚ)⁻¹ := by
     rw [hcurv]; ring
   set f1 := Fz r (y7 r a k i).symm
   set f2 := Fz r (y7 r a k (i + 1)).symm
   have hf1 : 3 ≤ f1 := hf _
   have hf2 : 3 ≤ f2 := hf _
   have hi1 : (f1 : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
   have hi2 : (f2 : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
   have hpos := hk w
   have hf2_le5 : f2 ≤ 5 := by
     by_contra hgt
     have h6 : (6 : ℚ) ≤ f2 := by exact_mod_cast (show 6 ≤ f2 by omega)
     have : (f2 : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) h6
     linarith
   have hf1_le5 : f1 ≤ 5 := by
     by_contra hgt
     have h6 : (6 : ℚ) ≤ f1 := by exact_mod_cast (show 6 ≤ f1 by omega)
     have : (f1 : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) h6
     linarith
   refine ⟨hf2_le5, ?_⟩
   interval_cases f1 <;> interval_cases f2 <;> norm_num at hcurv' hpos ⊢ <;> linarith
private lemma V6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hdi : Nat.card (G.neighborSet (w1 r a k i)) = 4)
   (hdi1 : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4)
   (hb : Fz r (y7 r a k i).symm ≤ 11) :
   Fz r (y7 r a k (i + 1)).symm ≤ 11 ∧
   (1 / 30 : ℚ) ≤ Kv r (z2 r a k i).snd := by
 obtain ⟨h3, h4, h5⟩ := W8 hr hmin hf hk hka hk42 i hdi hdi1
 have hge3 : 3 ≤ Nat.card (G.neighborSet (z2 r a k i).snd) := hmin _
 have hle5 : Nat.card (G.neighborSet (z2 r a k i).snd) ≤ 5 := k7 r hf hk _
 have hcases : Nat.card (G.neighborSet (z2 r a k i).snd) = 3 ∨
     Nat.card (G.neighborSet (z2 r a k i).snd) = 4 ∨
     Nat.card (G.neighborSet (z2 r a k i).snd) = 5 := by omega
 rcases hcases with hd3 | hd4 | hd5
 · obtain ⟨hfs, hc⟩ := h3 hd3; exact ⟨by omega, hc⟩
 · obtain ⟨_, hfs, hcurv⟩ := h4 hd4
   refine ⟨by omega, ?_⟩
   rw [hcurv]
   have hpos : (0 : ℚ) < Fz r (y7 r a k i).symm := by
     exact_mod_cast (show 0 < Fz r (y7 r a k i).symm by have := hf (y7 r a k i).symm; omega)
   have hle11 : (Fz r (y7 r a k i).symm : ℚ) ≤ 11 := by exact_mod_cast hb
   have h1 : (1 / 11 : ℚ) ≤ (Fz r (y7 r a k i).symm : ℚ)⁻¹ := by
     rw [one_div]; exact inv_anti₀ hpos hle11
   linarith
 · obtain ⟨hle5', hc⟩ := h5 hd5; exact ⟨by omega, hc⟩
private lemma c7 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hdprev : Nat.card (G.neighborSet (w1 r a k (i - 1))) = 3)
   (hdi : Nat.card (G.neighborSet (w1 r a k i)) = 4) :
   Fz r (y7 r a k i).symm ≤ 11 := by
 have hk0 : 0 < k := by omega
 have ht := j9 hr hmin hf hk hka hk42 i hdi
 have hmid := v3 hr hmin hf hk hka hk42 i hdi
 let w := (z2 r a k (i - 1)).snd
 have hr1 : r (z2 r a k (i - 1)).symm = (y8 r a k i).symm := hmid.1
 have hr2 : r (y8 r a k i).symm = y7 r a k i := ht.2.2.2.1
 have hsz_m : Fz r (y8 r a k i).symm = 3 := by
   rw [← hr1, y3, symm_symm, v2 hka (i - 1)]
   exact (w4 hr hf hk hka hk42 i hdi).2.1
 have hsz_t : Fz r (y7 r a k i) = 3 := ht.1
 have hsz_o : Fz r (z2 r a k (i - 1)).symm = z0 r a k (i - 2) := by
   have := w2 hr hmin hf hk hka hk42 (i - 1)
   rwa [sub_sub, show (1 : ZMod k) + 1 = 2 by ring] at this
 have hs_le6 : z0 r a k (i - 2) ≤ 6 := m7 hr hmin hf hk hka hk42 (i - 2)
 have hs_ge3 : 3 ≤ z0 r a k (i - 2) := hf _
 have hge3 : 3 ≤ Nat.card (G.neighborSet w) := hmin w
 have hle5 : Nat.card (G.neighborSet w) ≤ 5 := k7 r hf hk w
 by_cases hs3 : z0 r a k (i - 2) = 3
 ·
   let g := z2 r a k (i - 2)
   have hs3' : z0 r a k ((i - 1) - 1) = 3 := by
     rwa [sub_sub, show (1 : ZMod k) + 1 = 2 by ring]
   have h3 := (u0 r hs3').2
   have hp1 : Fp r (z5 r a k ((i - 1) - 1)).symm = g := by
     simp only [z7, symm_symm, g, z2]
     rw [sub_sub, show (1 : ZMod k) + 1 = 2 by ring]
   rw [hp1, (w6 hr hmin hf hk hka hk42 (i - 1)).1 hdprev] at h3
   have hrg : r g.symm = (z2 r a k (i - 1)).symm := h3
   have hfst_g : g.symm.fst = w := by rw [← g3 r hr, hrg]; rfl
   have hsz_g : Fz r g.symm ≤ 6 := by
     rw [← y3]
     apply g8 hr hmin hf hk hka hk42 (i - 2) (r g)
     · rw [g3 r hr, y4 hr]
     · intro heq
       have h1 : g = (z5 r a k (i - 2 - 1)).symm := by
         apply r.injective
         rw [heq, v1 hka hk0 (i - 2)]
       exact (g4 hr hmin hka hk0 (i - 2)).2 h1
   have hdeg_ge4 : 4 ≤ Nat.card (G.neighborSet w) := by
     by_contra hlt
     have hd3 : Nat.card (G.neighborSet g.symm.fst) = 3 := by rw [hfst_g]; omega
     obtain ⟨hper, _, _, _, _⟩ := w3 r hr g.symm hd3
     rw [hrg, hr1] at hper
     have heq : y7 r a k i = g.symm := hr2.symm.trans hper
     have hsnd := congrArg (fun d : G.Dart => d.snd) heq
     rw [ht.2.2.1] at hsnd
     change (z2 r a k i).snd = g.fst at hsnd
     rw [y4 hr] at hsnd
     exact z6 hr hmin hf hk hka hk42 i ⟨i - 2, hsnd.symm⟩
   have h45 : Nat.card (G.neighborSet w) = 4 ∨ Nat.card (G.neighborSet w) = 5 := by omega
   rcases h45 with hd4 | hd5
   · have hd4' : Nat.card (G.neighborSet g.symm.fst) = 4 := by rw [hfst_g]; exact hd4
     obtain ⟨hper, _, _⟩ := u1 r hr g.symm hd4'
     rw [hrg, hr1, hr2] at hper
     rw [← y3, hper]; omega
   · have hd5' : Nat.card (G.neighborSet g.symm.fst) = 5 := by rw [hfst_g]; exact hd5
     obtain ⟨_, _, hcurv⟩ := m4 r hr g.symm hd5'
     rw [hrg, hr1, hr2, hfst_g, hsz_o, hs3, hsz_m, hsz_t, y3] at hcurv
     have hi_g : (Fz r g.symm : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
     have hpos := hk w
     by_contra hgt
     have h12 : (12 : ℚ) ≤ Fz r (y7 r a k i).symm := by
       exact_mod_cast (show 12 ≤ Fz r (y7 r a k i).symm by omega)
     have hi_b : (Fz r (y7 r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
       rw [one_div]; exact inv_anti₀ (by norm_num) h12
     linarith
 ·
   have hs4 : 4 ≤ z0 r a k (i - 2) := by omega
   have hi_o : (Fz r (z2 r a k (i - 1)).symm : ℚ)⁻¹ ≤ 1 / 4 := by
     rw [hsz_o, one_div]
     exact inv_anti₀ (by norm_num) (by exact_mod_cast hs4)
   have h345 : Nat.card (G.neighborSet w) = 3 ∨
       Nat.card (G.neighborSet w) = 4 ∨ Nat.card (G.neighborSet w) = 5 := by omega
   rcases h345 with hd3 | hd4 | hd5
   · have hd3' : Nat.card (G.neighborSet (z2 r a k (i - 1)).symm.fst) = 3 := hd3
     obtain ⟨hper, _, _, _, _⟩ := w3 r hr (z2 r a k (i - 1)).symm hd3'
     rw [hr1, hr2] at hper
     rw [← y3, hper, hsz_o]; omega
   · have hd4' : Nat.card (G.neighborSet (z2 r a k (i - 1)).symm.fst) = 4 := hd4
     obtain ⟨_, _, hcurv⟩ := u1 r hr (z2 r a k (i - 1)).symm hd4'
     rw [hr1, hr2, hsz_m, hsz_t, y3] at hcurv
     change Kv r w = _ at hcurv
     have hpos := hk w
     by_contra hgt
     have h12 : (12 : ℚ) ≤ Fz r (y7 r a k i).symm := by
       exact_mod_cast (show 12 ≤ Fz r (y7 r a k i).symm by omega)
     have hi_b : (Fz r (y7 r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
       rw [one_div]; exact inv_anti₀ (by norm_num) h12
     norm_num at hcurv; linarith
   · have hd5' : Nat.card (G.neighborSet (z2 r a k (i - 1)).symm.fst) = 5 := hd5
     obtain ⟨_, _, hcurv⟩ := m4 r hr (z2 r a k (i - 1)).symm hd5'
     rw [hr1, hr2, hsz_m, hsz_t, y3] at hcurv
     change Kv r w = _ at hcurv
     have hi_x : (Fz r (r (r (y7 r a k i))) : ℚ)⁻¹ ≤ 1 / 3 := u7 r hf _
     have hpos := hk w
     by_contra hgt
     have h12 : (12 : ℚ) ≤ Fz r (y7 r a k i).symm := by
       exact_mod_cast (show 12 ≤ Fz r (y7 r a k i).symm by omega)
     have hi_b : (Fz r (y7 r a k i).symm : ℚ)⁻¹ ≤ 1 / 12 := by
       rw [one_div]; exact inv_anti₀ (by norm_num) h12
     norm_num at hcurv; linarith
private lemma l7 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) {i j : ZMod k} (hne : i ≠ j)
   (hdi : Nat.card (G.neighborSet (w1 r a k i)) = 4)
   (hdi1 : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4)
   (hdj : Nat.card (G.neighborSet (w1 r a k j)) = 4)
   (hdj1 : Nat.card (G.neighborSet (w1 r a k (j + 1))) = 4) :
   (z2 r a k i).snd ≠ (z2 r a k j).snd := by
 classical
 intro heq
 have hti2 := j9 hr hmin hf hk hka hk42 (i + 1) hdi1
 have htj2 := j9 hr hmin hf hk hka hk42 (j + 1) hdj1
 rw [add_sub_cancel_right] at hti2 htj2
 have hmidi := v3 hr hmin hf hk hka hk42 (i + 1) hdi1
 have hmidj := v3 hr hmin hf hk hka hk42 (j + 1) hdj1
 rw [add_sub_cancel_right] at hmidi hmidj
 let A : Finset G.Dart := {(z2 r a k i).symm, (y8 r a k (i + 1)).symm, y7 r a k (i + 1)}
 let B : Finset G.Dart := {(z2 r a k j).symm, (y8 r a k (j + 1)).symm, y7 r a k (j + 1)}
 have hA3 : A.card = 3 := by
   have h12 : (z2 r a k i).symm ≠ (y8 r a k (i + 1)).symm := by
     intro h
     have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i).fst = (y8 r a k (i + 1)).fst at this
     rw [y4 hr, k1 hr] at this
     have := j4 hr hmin hf hk hka hk42 this
     have h10 : (1 : ZMod k) = 0 := by linear_combination -this
     have : NeZero k := ⟨by omega⟩
     have hv := congrArg ZMod.val h10
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
   have h13 : (z2 r a k i).symm ≠ y7 r a k (i + 1) := by
     intro h
     have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i).fst = (y7 r a k (i + 1)).snd at this
     rw [y4 hr, hti2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
   have h23 : (y8 r a k (i + 1)).symm ≠ y7 r a k (i + 1) := by
     intro h
     have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (i + 1)).fst = (y7 r a k (i + 1)).snd at this
     rw [k1 hr, hti2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨i + 1, this⟩
   simp only [A]
   rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
   simp [h12, h13]
 have hB3 : B.card = 3 := by
   have h12 : (z2 r a k j).symm ≠ (y8 r a k (j + 1)).symm := by
     intro h
     have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k j).fst = (y8 r a k (j + 1)).fst at this
     rw [y4 hr, k1 hr] at this
     have := j4 hr hmin hf hk hka hk42 this
     have h10 : (1 : ZMod k) = 0 := by linear_combination -this
     have : NeZero k := ⟨by omega⟩
     have hv := congrArg ZMod.val h10
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
   have h13 : (z2 r a k j).symm ≠ y7 r a k (j + 1) := by
     intro h
     have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k j).fst = (y7 r a k (j + 1)).snd at this
     rw [y4 hr, htj2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (j + 1) ⟨j, this⟩
   have h23 : (y8 r a k (j + 1)).symm ≠ y7 r a k (j + 1) := by
     intro h
     have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (j + 1)).fst = (y7 r a k (j + 1)).snd at this
     rw [k1 hr, htj2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (j + 1) ⟨j + 1, this⟩
   simp only [B]
   rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
   simp [h12, h13]
 have hdisj : Disjoint A B := by
   rw [disjoint_left]
   intro x hxA hxB
   simp only [A, B, mem_insert, mem_singleton] at hxA hxB
   rcases hxA with rfl | rfl | rfl <;> rcases hxB with h | h | h
   · have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i).fst = (z2 r a k j).fst at this
     rw [y4 hr, y4 hr] at this
     exact hne (j4 hr hmin hf hk hka hk42 this)
   · have h1 := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i).fst = (y8 r a k (j + 1)).fst at h1
     rw [y4 hr, k1 hr] at h1
     have hij : i = j + 1 := j4 hr hmin hf hk hka hk42 h1
     rw [← hij] at h
     have hsym : z2 r a k i = y8 r a k i := by
       have := congrArg SimpleGraph.Dart.symm h; simpa using this
     have hd4' : Nat.card (G.neighborSet (z2 r a k i).fst) = 4 := by
       rw [y4 hr]; exact hdi
     obtain ⟨_, hnodup, _⟩ := u1 r hr (z2 r a k i) hd4'
     simp only [List.nodup_cons, mem_cons, not_or] at hnodup
     exact hnodup.1.1 hsym
   · have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i).fst = (y7 r a k (j + 1)).snd at this
     rw [y4 hr, htj2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (j + 1) ⟨i, this⟩
   · have h1 := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (i + 1)).fst = (z2 r a k j).fst at h1
     rw [k1 hr, y4 hr] at h1
     have hij : i + 1 = j := j4 hr hmin hf hk hka hk42 h1
     rw [hij] at h
     have hsym : y8 r a k j = z2 r a k j := by
       have := congrArg SimpleGraph.Dart.symm h; simpa using this
     have hd4' : Nat.card (G.neighborSet (z2 r a k j).fst) = 4 := by
       rw [y4 hr]; exact hdj
     obtain ⟨_, hnodup, _⟩ := u1 r hr (z2 r a k j) hd4'
     simp only [List.nodup_cons, mem_cons, not_or] at hnodup
     exact hnodup.1.1 hsym.symm
   · have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (i + 1)).fst = (y8 r a k (j + 1)).fst at this
     rw [k1 hr, k1 hr] at this
     have := j4 hr hmin hf hk hka hk42 this
     exact hne (by linear_combination this)
   · have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (i + 1)).fst = (y7 r a k (j + 1)).snd at this
     rw [k1 hr, htj2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (j + 1) ⟨i + 1, this⟩
   · have := congrArg (fun d : G.Dart => d.snd) h
     change (y7 r a k (i + 1)).snd = (z2 r a k j).fst at this
     rw [hti2.2.2.1, y4 hr] at this
     exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨j, this.symm⟩
   · have := congrArg (fun d : G.Dart => d.snd) h
     change (y7 r a k (i + 1)).snd = (y8 r a k (j + 1)).fst at this
     rw [hti2.2.2.1, k1 hr] at this
     exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨j + 1, this.symm⟩
   · have h2 : (y8 r a k (i + 1)).symm = (y8 r a k (j + 1)).symm :=
       r.injective (hti2.2.2.2.1.trans (h.trans htj2.2.2.2.1.symm))
     have := congrArg (fun d : G.Dart => d.snd) h2
     change (y8 r a k (i + 1)).fst = (y8 r a k (j + 1)).fst at this
     rw [k1 hr, k1 hr] at this
     have := j4 hr hmin hf hk hka hk42 this
     exact hne (by linear_combination this)
 have hsub : A ∪ B ⊆ univ.filter (fun d : G.Dart => d.fst = (z2 r a k i).snd) := by
   intro x hx
   rw [mem_filter]
   refine ⟨mem_univ x, ?_⟩
   simp only [mem_union, A, B, mem_insert, mem_singleton] at hx
   rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl)
   · rfl
   · exact hmidi.2
   · exact hti2.2.1
   · exact heq.symm
   · exact hmidj.2.trans heq.symm
   · exact htj2.2.1.trans heq.symm
 have hcard6 : 6 ≤ Nat.card (G.neighborSet (z2 r a k i).snd) := by
   rw [← k4]
   calc 6 = A.card + B.card := by omega
     _ = (A ∪ B).card := (card_union_of_disjoint hdisj).symm
     _ ≤ _ := card_le_card hsub
 have hle5 := k7 r hf hk (z2 r a k i).snd
 omega
private lemma Y2 (hconn : G.Connected) {S : Set (Fin n)}
   (hne : S.Nonempty) (hclosed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S) :
   ∀ x : Fin n, x ∈ S := by
 obtain ⟨v0, hv0⟩ := hne
 intro x
 have hreach := hconn v0 x
 obtain ⟨p⟩ := hreach
 induction p with
 | nil => exact hv0
 | cons hadj _ ih =>
   exact ih (hclosed _ hv0 _ hadj)
private lemma q0 {v : Fin n} (S : Finset (Fin n))
   (hcard : Nat.card (G.neighborSet v) = S.card)
   (hsub : ∀ w ∈ S, G.Adj v w) :
   ∀ w, G.Adj v w ↔ w ∈ S := by
 classical
 let N := univ.filter (fun w => G.Adj v w)
 have hSN : S ⊆ N := fun w hw => mem_filter.mpr ⟨mem_univ w, hsub w hw⟩
 have hNcard : N.card = Nat.card (G.neighborSet v) := by
   rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
   rfl
 have hEq : S = N := Finset.eq_of_subset_of_card_le hSN (by omega)
 intro w
 rw [hEq]
 simp [N]
private lemma Z4 {M : ℕ} (a b : Fin M) :
   (b - a).val = if a.val ≤ b.val then b.val - a.val else b.val + M - a.val := by
 rw [Fin.val_sub]
 have ha := a.isLt; have hb := b.isLt
 split_ifs with h
 · have h1 : M - a.val + b.val = (b.val - a.val) + M := by omega
   rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
 · have h1 : M - a.val + b.val = b.val + M - a.val := by omega
   rw [h1, Nat.mod_eq_of_lt (by omega)]
private lemma f5 (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (he : n + Nat.card (Quot (Fp r).SameCycle) = Nat.card G.edgeSet + 2)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k)
   (hall : ∀ i : ZMod k, z0 r a k i = 4) : False := by
 classical
 have hk0 : 0 < k := by omega
 have : NeZero k := ⟨by omega⟩
 have hmin := hp.2.1
 let v := w1 r a k
 let u : ZMod k → Fin n := fun i => (z2 r a k i).snd
 have hv_inj : Function.Injective v := j4 hr hmin hf hk hka hk42
 have hu_inj : Function.Injective u := by
   intro i j hij
   by_contra hne
   exact l6 hr hmin hf hk hka hk42 hne (hall (i - 1)) (hall i) (hall (j - 1)) (hall j) hij
 have hu_not_v : ∀ i j : ZMod k, u i ≠ v j := fun i j h =>
   z6 hr hmin hf hk hka hk42 i ⟨j, h.symm⟩
 have hdeg_v : ∀ i : ZMod k, Nat.card (G.neighborSet (v i)) = 3 := fun i =>
   u8 hr hmin hf hk hka hk42 i (Or.inl (by rw [hall i]))
 have hcurv_v : ∀ i : ZMod k, Kv r (v i) = (k : ℚ)⁻¹ := by
   intro i
   obtain ⟨_, hcurv, _⟩ := u2 hr hf hk hka hk42 i (hdeg_v i)
   rw [hall (i - 1), hall i] at hcurv
   linarith
 by_cases hall_u3 : ∀ i : ZMod k, Nat.card (G.neighborSet (u i)) = 3
 ·
   have hkv : ∀ i : ZMod k, ∀ w, G.Adj (v i) w ↔ w = v (i - 1) ∨ w = v (i + 1) ∨ w = u i := by
     intro i
     have h12 : v (i - 1) ≠ v (i + 1) := by
       intro h
       have hij := hv_inj h
       have h2 : ((2 : ℕ) : ZMod k) = 0 := by
         have : (2 : ZMod k) = 0 := by linear_combination -hij
         simpa using this
       have hv := congrArg ZMod.val h2
       rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
     have h13 : v (i - 1) ≠ u i := (hu_not_v i (i - 1)).symm
     have h23 : v (i + 1) ≠ u i := (hu_not_v i (i + 1)).symm
     let S : Finset (Fin n) := {v (i - 1), v (i + 1), u i}
     have hScard : S.card = 3 := by
       simp only [S]
       rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
       simp [h12, h13]
     have hsub : ∀ w ∈ S, G.Adj (v i) w := by
       intro w hw
       simp only [S, mem_insert, mem_singleton] at hw
       rcases hw with rfl | rfl | rfl
       · have hadj := (z5 r a k (i - 1)).adj
         rw [g6 hr hka hk0 (i - 1), sub_add_cancel] at hadj
         exact hadj.symm
       · have hadj := (z5 r a k i).adj
         rw [g6 hr hka hk0 i] at hadj
         exact hadj
       · have hadj := (z2 r a k i).adj
         rw [y4 hr] at hadj
         exact hadj
     intro w
     rw [q0 S (by rw [hdeg_v i, hScard]) hsub]
     simp [S]
   have hku : ∀ i : ZMod k, ∀ w, G.Adj (u i) w ↔ w = u (i - 1) ∨ w = u (i + 1) ∨ w = v i := by
     intro i
     have h12 : u (i - 1) ≠ u (i + 1) := by
       intro h
       have hij := hu_inj h
       have h2 : ((2 : ℕ) : ZMod k) = 0 := by
         have : (2 : ZMod k) = 0 := by linear_combination -hij
         simpa using this
       have hv := congrArg ZMod.val h2
       rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
     have h13 : u (i - 1) ≠ v i := hu_not_v (i - 1) i
     have h23 : u (i + 1) ≠ v i := hu_not_v (i + 1) i
     let S : Finset (Fin n) := {u (i - 1), u (i + 1), v i}
     have hScard : S.card = 3 := by
       simp only [S]
       rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
       simp [h12, h13]
     have hsub : ∀ w ∈ S, G.Adj (u i) w := by
       intro w hw
       simp only [S, mem_insert, mem_singleton] at hw
       rcases hw with rfl | rfl | rfl
       · have hq := j6 hr hmin hf hk hka hk42 (i - 1) (hall (i - 1))
         rw [sub_add_cancel] at hq
         have hadj := (w8 r a k (i - 1)).adj
         rw [hq.2.1, hq.2.2.1] at hadj
         exact hadj.symm
       · have hq := j6 hr hmin hf hk hka hk42 i (hall i)
         have hadj := (w8 r a k i).adj
         rw [hq.2.1, hq.2.2.1] at hadj
         exact hadj
       · have hadj := (z2 r a k i).adj
         rw [y4 hr] at hadj
         exact hadj.symm
     intro w
     rw [q0 S (by rw [hall_u3 i, hScard]) hsub]
     simp [S]
   let f : Fin k × Fin 2 → Fin n := fun p =>
     if p.2 = 0 then v (p.1.val : ZMod k) else u (p.1.val : ZMod k)
   have hf0 : ∀ i : Fin k, f (i, 0) = v (i.val : ZMod k) := fun i => by simp [f]
   have hf1 : ∀ i : Fin k, f (i, 1) = u (i.val : ZMod k) := fun i => by simp [f]
   have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by
     fin_cases b
     · left; rfl
     · right; rfl
   have hf_inj : Function.Injective f := by
     rintro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
     rcases hfin2 b1 with rfl | rfl <;> rcases hfin2 b2 with rfl | rfl
     · rw [hf0, hf0] at heq
       have h1 := hv_inj heq
       have hv1 := congrArg ZMod.val h1
       rw [ZMod.val_natCast_of_lt i1.isLt, ZMod.val_natCast_of_lt i2.isLt] at hv1
       exact Prod.ext (Fin.ext hv1) rfl
     · rw [hf0, hf1] at heq
       exact False.elim ((hu_not_v _ _).symm heq)
     · rw [hf1, hf0] at heq
       exact False.elim (hu_not_v _ _ heq)
     · rw [hf1, hf1] at heq
       have h1 := hu_inj heq
       have hv1 := congrArg ZMod.val h1
       rw [ZMod.val_natCast_of_lt i1.isLt, ZMod.val_natCast_of_lt i2.isLt] at hv1
       exact Prod.ext (Fin.ext hv1) rfl
   have hf_surj : Function.Surjective f := by
     have hv_mem : ∀ i : ZMod k, v i ∈ Set.range f := fun i =>
       ⟨(⟨i.val, i.val_lt⟩, 0), by rw [hf0, natCast_zmod_val]⟩
     have hu_mem : ∀ i : ZMod k, u i ∈ Set.range f := fun i =>
       ⟨(⟨i.val, i.val_lt⟩, 1), by rw [hf1, natCast_zmod_val]⟩
     intro x
     apply Y2 hp.1 ⟨v 0, hv_mem 0⟩
     rintro _ ⟨⟨i, b⟩, rfl⟩ w hadj
     rcases hfin2 b with rfl | rfl
     · rw [hf0, hkv] at hadj
       rcases hadj with rfl | rfl | rfl
       · exact hv_mem _
       · exact hv_mem _
       · exact hu_mem _
     · rw [hf1, hku] at hadj
       rcases hadj with rfl | rfl | rfl
       · exact hu_mem _
       · exact hu_mem _
       · exact hv_mem _
   have hcycle : ∀ i j : Fin k,
       (SimpleGraph.cycleGraph k).Adj i j ↔
       (j.val : ZMod k) = (i.val : ZMod k) - 1 ∨ (j.val : ZMod k) = (i.val : ZMod k) + 1 := by
     have hcast : ∀ (m : ℕ) (a b : Fin (m + 2)),
         (a - b = (1 : Fin (m + 2)) ↔ (a.val : ZMod (m + 2)) - (b.val : ZMod (m + 2)) = 1) := by
       intro m a b
       have : NeZero (m + 2) := ⟨by omega⟩
       constructor
       · intro h
         have hv : (a - b).val = (1 : Fin (m + 2)).val := congrArg Fin.val h
         rw [Z4 b a] at hv
         have h1 : (1 : Fin (m + 2)).val = 1 := by
           change 1 % (m + 2) = 1
           exact Nat.mod_eq_of_lt (by omega)
         rw [h1] at hv
         split_ifs at hv with hle
         · have ha : a.val = b.val + 1 := by omega
           rw [ha]; push_cast; ring
         · have ha : a.val + (m + 2) = b.val + 1 := by omega
           have hq : ((a.val + (m + 2) : ℕ) : ZMod (m + 2)) = ((b.val + 1 : ℕ) : ZMod (m + 2)) :=
             congrArg Nat.cast ha
           push_cast at hq
           have h0 : ((m + 2 : ℕ) : ZMod (m + 2)) = 0 := ZMod.natCast_self (m + 2)
           push_cast at h0
           linear_combination hq - h0
       · intro h
         have heq : (a.val : ZMod (m + 2)) = (b.val : ZMod (m + 2)) + 1 := by linear_combination h
         have hval := congrArg ZMod.val heq
         have hone : (1 : ZMod (m + 2)).val = 1 := by
           rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
         rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_add, ZMod.val_natCast_of_lt b.isLt, hone] at hval
         ext
         rw [Z4 b a]
         have h1 : (1 : Fin (m + 2)).val = 1 := by
           change 1 % (m + 2) = 1
           exact Nat.mod_eq_of_lt (by omega)
         rw [h1]
         by_cases hlt : b.val + 1 < m + 2
         · rw [Nat.mod_eq_of_lt hlt] at hval
           have : b.val ≤ a.val := by omega
           rw [if_pos this]; omega
         · have hb : b.val = m + 1 := by have := b.isLt; omega
           have hbm : b.val + 1 = m + 2 := by omega
           rw [hbm, Nat.mod_self] at hval
           have : ¬ b.val ≤ a.val := by omega
           rw [if_neg this]; omega
     have hgen : ∀ (m : ℕ) (i j : Fin (m + 2)),
         (SimpleGraph.cycleGraph (m + 2)).Adj i j ↔
         (j.val : ZMod (m + 2)) = (i.val : ZMod (m + 2)) - 1 ∨
         (j.val : ZMod (m + 2)) = (i.val : ZMod (m + 2)) + 1 := by
       intro m i j
       rw [SimpleGraph.cycleGraph_adj, hcast m i j, hcast m j i]
       constructor
       · rintro (h | h)
         · left; linear_combination -h
         · right; linear_combination h
       · rintro (h | h)
         · left; linear_combination -h
         · right; linear_combination h
     intro i j
     have hkm' : k = (k - 2) + 2 := by omega
     revert i j
     rw [hkm']
     exact hgen (k - 2)
   have hprism_adj : ∀ p q : Fin k × Fin 2,
       ((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))).Adj p q ↔
       G.Adj (f p) (f q) := by
     rintro ⟨i1, b1⟩ ⟨i2, b2⟩
     simp only [SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
     rcases hfin2 b1 with rfl | rfl <;> rcases hfin2 b2 with rfl | rfl
     · rw [hf0, hf0, hkv, hcycle]
       have hne : v (i2.val : ZMod k) ≠ u (i1.val : ZMod k) := (hu_not_v _ _).symm
       simp [hne, hv_inj.eq_iff]
     · rw [hf0, hf1, hkv]
       have h1 : u (i2.val : ZMod k) ≠ v ((i1.val : ZMod k) - 1) := hu_not_v _ _
       have h2 : u (i2.val : ZMod k) ≠ v ((i1.val : ZMod k) + 1) := hu_not_v _ _
       simp only [h1, h2, false_or, hu_inj.eq_iff, ne_eq, zero_ne_one, and_false, false_or,
         not_false_eq_true, true_and]
       constructor
       · rintro rfl; rfl
       · intro h
         have hv := congrArg ZMod.val h
         rw [ZMod.val_natCast_of_lt i2.isLt, ZMod.val_natCast_of_lt i1.isLt] at hv
         exact Fin.ext hv.symm
     · rw [hf1, hf0, hku]
       have h1 : v (i2.val : ZMod k) ≠ u ((i1.val : ZMod k) - 1) := (hu_not_v _ _).symm
       have h2 : v (i2.val : ZMod k) ≠ u ((i1.val : ZMod k) + 1) := (hu_not_v _ _).symm
       simp only [h1, h2, false_or, hv_inj.eq_iff, ne_eq, one_ne_zero, and_false, false_or,
         not_false_eq_true, true_and]
       constructor
       · rintro rfl; rfl
       · intro h
         have hv := congrArg ZMod.val h
         rw [ZMod.val_natCast_of_lt i2.isLt, ZMod.val_natCast_of_lt i1.isLt] at hv
         exact Fin.ext hv.symm
     · rw [hf1, hf1, hku, hcycle]
       have hne : u (i2.val : ZMod k) ≠ v (i1.val : ZMod k) := hu_not_v _ _
       simp [hne, hu_inj.eq_iff]
   let eIso : ((SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))) ≃g G :=
     { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
       map_rel_iff' := fun {p q} => (hprism_adj p q).symm }
   exact (hp.2.2.1 k (by omega)).1 ⟨eIso.symm⟩
 ·
   push Not at hall_u3
   obtain ⟨i0, hi0_ne3⟩ := hall_u3
   obtain ⟨h34, _, h4⟩ := W6 hr hmin hf hk hka hk42 i0 (hall (i0 - 1)) (hall i0)
   have hi0_4 : Nat.card (G.neighborSet (u i0)) = 4 := h34.resolve_left hi0_ne3
   obtain ⟨hb0, hc0⟩ := h4 hi0_4
   have hprop : ∀ t : ℕ, Fz r (w8 r a k (i0 + (t : ZMod k))).symm ≤ 11 ∧
       (1 / 30 : ℚ) ≤ Kv r (u (i0 + (t : ZMod k))) := by
     intro t
     induction t with
     | zero => exact ⟨by simpa using (show Fz r (w8 r a k i0).symm ≤ 11 by omega), by simpa using hc0⟩
     | succ t ih =>
       have hstep := K5 hr hmin hf hk hka hk42 (i0 + (t : ZMod k) + 1)
         (hall _) (hall _) (by simpa [add_sub_cancel_right] using ih.1)
       simpa [Nat.cast_add, add_assoc] using hstep
   have hu_curv : ∀ j : ZMod k, (1 / 30 : ℚ) ≤ Kv r (u j) := by
     intro j
     have h := (hprop (j - i0).val).2
     rw [natCast_zmod_val, add_sub_cancel] at h
     exact h
   let V0 : Finset (Fin n) := univ.image v
   let U0 : Finset (Fin n) := univ.image u
   have hdisj : Disjoint V0 U0 := by
     rw [disjoint_left]
     intro x hxV hxU
     simp only [V0, U0, Finset.mem_image, mem_univ, true_and] at hxV hxU
     obtain ⟨i, rfl⟩ := hxV
     obtain ⟨j, hj⟩ := hxU
     exact hu_not_v j i hj
   have hsum_V0 : ∑ x ∈ V0, Kv r x = 1 := by
     rw [Finset.sum_image (fun i _ j _ h => hv_inj h)]
     simp_rw [hcurv_v]
     rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
     have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
     field_simp [hkpos]
   have hsum_U0 : (k : ℚ) / 30 ≤ ∑ x ∈ U0, Kv r x := by
     rw [Finset.sum_image (fun i _ j _ h => hu_inj h)]
     calc (k : ℚ) / 30 = ∑ _j : ZMod k, (1 / 30 : ℚ) := by
           rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
       _ ≤ ∑ j : ZMod k, Kv r (u j) := sum_le_sum (fun j _ => hu_curv j)
   have hgb := V7 G r he
   have hsub : ∑ x ∈ V0 ∪ U0, Kv r x ≤ ∑ x : Fin n, Kv r x :=
     Finset.sum_le_univ_sum_of_nonneg (fun x => le_of_lt (hk x))
   rw [sum_union hdisj, hsum_V0, hgb] at hsub
   have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
   linarith
private lemma i7 (hp : IsPCC G) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (he : n + Nat.card (Quot (Fp r).SameCycle) = Nat.card G.edgeSet + 2)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k)
   (hall : ∀ i : ZMod k, Nat.card (G.neighborSet (w1 r a k i)) = 4) : False := by
 classical
 have hk0 : 0 < k := by omega
 have : NeZero k := ⟨by omega⟩
 have hmin := hp.2.1
 let v := w1 r a k
 let w : ZMod k → Fin n := fun i => (z2 r a k i).snd
 have hv_inj : Function.Injective v := j4 hr hmin hf hk hka hk42
 have hw_inj : Function.Injective w := by
   intro i j hij
   by_contra hne
   exact l7 hr hmin hf hk hka hk42 hne (hall i) (hall (i + 1)) (hall j) (hall (j + 1)) hij
 have hw_not_v : ∀ i j : ZMod k, w i ≠ v j := fun i j h =>
   z6 hr hmin hf hk hka hk42 i ⟨j, h.symm⟩
 have hcurv_v : ∀ i : ZMod k, Kv r (v i) = (k : ℚ)⁻¹ := fun i =>
   (w4 hr hf hk hka hk42 i (hall i)).2.2.2.2
 by_cases hall_w4 : ∀ i : ZMod k, Nat.card (G.neighborSet (w i)) = 4
 ·
   have hkv : ∀ i : ZMod k, ∀ x, G.Adj (v i) x ↔
       x = v (i - 1) ∨ x = v (i + 1) ∨ x = w (i - 1) ∨ x = w i := by
     intro i
     have h12 : v (i - 1) ≠ v (i + 1) := by
       intro h
       have hij := hv_inj h
       have h2 : ((2 : ℕ) : ZMod k) = 0 := by
         have : (2 : ZMod k) = 0 := by linear_combination -hij
         simpa using this
       have hv := congrArg ZMod.val h2
       rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
     have h34 : w (i - 1) ≠ w i := by
       intro h
       have hij := hw_inj h
       have h1 : ((1 : ℕ) : ZMod k) = 0 := by
         have : (1 : ZMod k) = 0 := by linear_combination -hij
         simpa using this
       have hv := congrArg ZMod.val h1
       rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
     let S : Finset (Fin n) := {v (i - 1), v (i + 1), w (i - 1), w i}
     have hScard : S.card = 4 := by
       simp only [S]
       rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
       · simp [(hw_not_v _ _).symm]
       · simp [h12, (hw_not_v _ _).symm]
     have hsub : ∀ x ∈ S, G.Adj (v i) x := by
       intro x hx
       simp only [S, mem_insert, mem_singleton] at hx
       rcases hx with rfl | rfl | rfl | rfl
       · have hadj := (z5 r a k (i - 1)).adj
         rw [g6 hr hka hk0 (i - 1), sub_add_cancel] at hadj
         exact hadj.symm
       · have hadj := (z5 r a k i).adj
         rw [g6 hr hka hk0 i] at hadj
         exact hadj
       · have hadj := (y8 r a k i).adj
         rw [k1 hr, (v3 hr hmin hf hk hka hk42 i (hall i)).2] at hadj
         exact hadj
       · have hadj := (z2 r a k i).adj
         rw [y4 hr] at hadj
         exact hadj
     intro x
     rw [q0 S (by rw [hall i, hScard]) hsub]
     simp [S]
   have hkw : ∀ i : ZMod k, ∀ x, G.Adj (w i) x ↔
       x = w (i - 1) ∨ x = w (i + 1) ∨ x = v i ∨ x = v (i + 1) := by
     intro i
     have h12 : w (i - 1) ≠ w (i + 1) := by
       intro h
       have hij := hw_inj h
       have h2 : ((2 : ℕ) : ZMod k) = 0 := by
         have : (2 : ZMod k) = 0 := by linear_combination -hij
         simpa using this
       have hv := congrArg ZMod.val h2
       rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
     have h34 : v i ≠ v (i + 1) := by
       intro h
       have hij := hv_inj h
       have h1 : ((1 : ℕ) : ZMod k) = 0 := by
         have : (1 : ZMod k) = 0 := by linear_combination -hij
         simpa using this
       have hv := congrArg ZMod.val h1
       rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
     let S : Finset (Fin n) := {w (i - 1), w (i + 1), v i, v (i + 1)}
     have hScard : S.card = 4 := by
       simp only [S]
       rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
       · simp [hw_not_v]
       · simp [h12, hw_not_v]
     have hsub : ∀ x ∈ S, G.Adj (w i) x := by
       intro x hx
       simp only [S, mem_insert, mem_singleton] at hx
       rcases hx with rfl | rfl | rfl | rfl
       · have ht := j9 hr hmin hf hk hka hk42 i (hall i)
         have hadj := (y7 r a k i).adj
         rw [ht.2.1, ht.2.2.1] at hadj
         exact hadj.symm
       · have ht := j9 hr hmin hf hk hka hk42 (i + 1) (hall (i + 1))
         rw [add_sub_cancel_right] at ht
         have hadj := (y7 r a k (i + 1)).adj
         rw [ht.2.1, ht.2.2.1] at hadj
         exact hadj
       · have hadj := (z2 r a k i).adj
         rw [y4 hr] at hadj
         exact hadj.symm
       · have hadj := (y8 r a k (i + 1)).adj
         rw [k1 hr,
           (v3 hr hmin hf hk hka hk42 (i + 1) (hall (i + 1))).2,
           add_sub_cancel_right] at hadj
         exact hadj.symm
     intro x
     rw [q0 S (by rw [hall_w4 i, hScard]) hsub]
     simp [S]
   let f : Fin (2 * k) → Fin n := fun x =>
     if x.val % 2 = 0 then v ((x.val / 2 : ℕ) : ZMod k) else w ((x.val / 2 : ℕ) : ZMod k)
   have hf_inj : Function.Injective f := by
     intro x y heq
     by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0
     · simp only [f, if_pos hx, if_pos hy] at heq
       have h1 := hv_inj heq
       have hv1 := congrArg ZMod.val h1
       rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
       exact Fin.ext (by omega)
     · simp only [f, if_pos hx, if_neg hy] at heq
       exact False.elim ((hw_not_v _ _).symm heq)
     · simp only [f, if_neg hx, if_pos hy] at heq
       exact False.elim (hw_not_v _ _ heq)
     · simp only [f, if_neg hx, if_neg hy] at heq
       have h1 := hw_inj heq
       have hv1 := congrArg ZMod.val h1
       rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
       exact Fin.ext (by omega)
   have hf_surj : Function.Surjective f := by
     have hv_mem : ∀ i : ZMod k, v i ∈ Set.range f := fun i =>
       ⟨⟨2 * i.val, by have := i.val_lt; omega⟩, by
         simp only [f]
         rw [if_pos (by omega), Nat.mul_div_right _ (by omega), natCast_zmod_val]⟩
     have hw_mem : ∀ i : ZMod k, w i ∈ Set.range f := fun i =>
       ⟨⟨2 * i.val + 1, by have := i.val_lt; omega⟩, by
         simp only [f]
         rw [if_neg (by omega), show (2 * i.val + 1) / 2 = i.val by omega, natCast_zmod_val]⟩
     intro x
     apply Y2 hp.1 ⟨v 0, hv_mem 0⟩
     rintro _ ⟨y, rfl⟩ z hadj
     by_cases hy : y.val % 2 = 0
     · simp only [f, if_pos hy] at hadj
       rw [hkv] at hadj
       rcases hadj with rfl | rfl | rfl | rfl
       · exact hv_mem _
       · exact hv_mem _
       · exact hw_mem _
       · exact hw_mem _
     · simp only [f, if_neg hy] at hadj
       rw [hkw] at hadj
       rcases hadj with rfl | rfl | rfl | rfl
       · exact hw_mem _
       · exact hw_mem _
       · exact hv_mem _
       · exact hv_mem _
   have hanti : ∀ x y : Fin (2 * k),
       (antiprismGraph k).Adj x y ↔ G.Adj (f x) (f y) := by
     intro x y
     have hadj_iff : (antiprismGraph k).Adj x y ↔
         x ≠ y ∧ ((y - x).val ≤ 2 ∨ (x - y).val ≤ 2) := by
       simp [antiprismGraph, SimpleGraph.fromRel_adj]
     rw [hadj_iff]
     have hsub_le2 : ∀ a b : Fin (2 * k),
         (a ≠ b ∧ ((b - a).val ≤ 2 ∨ (a - b).val ≤ 2)) ↔
         (b.val = a.val + 1 ∨ b.val + 2 * k = a.val + 1 ∨
          b.val = a.val + 2 ∨ b.val + 2 * k = a.val + 2 ∨
          a.val = b.val + 1 ∨ a.val + 2 * k = b.val + 1 ∨
          a.val = b.val + 2 ∨ a.val + 2 * k = b.val + 2) := by
       intro a b
       rw [Z4 a b, Z4 b a]
       have ha := a.isLt; have hb := b.isLt
       have hne_iff : a ≠ b ↔ a.val ≠ b.val := ⟨fun h h' => h (Fin.ext h'), fun h h' => h (congrArg Fin.val h')⟩
       rw [hne_iff]
       split_ifs <;> omega
     rw [hsub_le2 x y]
     have hq_eq : ∀ p q : ℕ, p < k → q < k →
         ((p : ZMod k) = (q : ZMod k) ↔ p = q) := fun p q hp hq => by
       constructor
       · intro h; have := congrArg ZMod.val h
         rwa [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at this
       · rintro rfl; rfl
     have hq_pred : ∀ p q : ℕ, p < k → q < k →
         ((q : ZMod k) = (p : ZMod k) - 1 ↔ q + 1 = p ∨ q + 1 = p + k) := fun p q hp hq => by
       constructor
       · intro h
         have h1 : ((q + 1 : ℕ) : ZMod k) = (p : ZMod k) := by
           push_cast; linear_combination h
         have hv := congrArg ZMod.val h1
         rw [val_natCast, ZMod.val_natCast_of_lt hp] at hv
         by_cases hlt : q + 1 < k
         · left; rwa [Nat.mod_eq_of_lt hlt] at hv
         · right
           have hq1 : q + 1 = k := by omega
           rw [hq1, Nat.mod_self] at hv; omega
       · rintro (h | h)
         · have h1 : ((q + 1 : ℕ) : ZMod k) = (p : ZMod k) := by rw [h]
           push_cast at h1; linear_combination h1
         · have h1 : ((q + 1 : ℕ) : ZMod k) = ((p + k : ℕ) : ZMod k) := by rw [h]
           push_cast at h1
           rw [ZMod.natCast_self, add_zero] at h1
           linear_combination h1
     have hq_succ : ∀ p q : ℕ, p < k → q < k →
         ((q : ZMod k) = (p : ZMod k) + 1 ↔ p + 1 = q ∨ p + 1 = q + k) := fun p q hp hq => by
       constructor
       · intro h
         have h1 : ((p + 1 : ℕ) : ZMod k) = (q : ZMod k) := by
           push_cast; linear_combination -h
         have hv := congrArg ZMod.val h1
         rw [val_natCast, ZMod.val_natCast_of_lt hq] at hv
         by_cases hlt : p + 1 < k
         · left; rwa [Nat.mod_eq_of_lt hlt] at hv
         · right
           have hp1 : p + 1 = k := by omega
           rw [hp1, Nat.mod_self] at hv; omega
       · rintro (h | h)
         · have h1 : ((p + 1 : ℕ) : ZMod k) = (q : ZMod k) := by rw [h]
           push_cast at h1; linear_combination -h1
         · have h1 : ((p + 1 : ℕ) : ZMod k) = ((q + k : ℕ) : ZMod k) := by rw [h]
           push_cast at h1
           rw [ZMod.natCast_self, add_zero] at h1
           linear_combination -h1
     have hxlt := x.isLt; have hylt := y.isLt
     by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0
     · simp only [f, if_pos hx, if_pos hy]
       rw [hkv]
       have h3 : v (y.val / 2 : ℕ) ≠ w ((x.val / 2 : ℕ) - 1) := (hw_not_v _ _).symm
       have h4 : v (y.val / 2 : ℕ) ≠ w (x.val / 2 : ℕ) := (hw_not_v _ _).symm
       simp only [h3, h4, or_false, hv_inj.eq_iff]
       rw [hq_pred _ _ (by omega) (by omega), hq_succ _ _ (by omega) (by omega)]
       omega
     · simp only [f, if_pos hx, if_neg hy]
       rw [hkv]
       have h1 : w (y.val / 2 : ℕ) ≠ v ((x.val / 2 : ℕ) - 1) := hw_not_v _ _
       have h2 : w (y.val / 2 : ℕ) ≠ v ((x.val / 2 : ℕ) + 1) := hw_not_v _ _
       simp only [h1, h2, false_or, hw_inj.eq_iff]
       rw [hq_pred _ _ (by omega) (by omega), hq_eq _ _ (by omega) (by omega)]
       omega
     · simp only [f, if_neg hx, if_pos hy]
       rw [hkw]
       have h1 : v (y.val / 2 : ℕ) ≠ w ((x.val / 2 : ℕ) - 1) := (hw_not_v _ _).symm
       have h2 : v (y.val / 2 : ℕ) ≠ w ((x.val / 2 : ℕ) + 1) := (hw_not_v _ _).symm
       simp only [h1, h2, false_or, hv_inj.eq_iff]
       rw [hq_eq _ _ (by omega) (by omega), hq_succ _ _ (by omega) (by omega)]
       omega
     · simp only [f, if_neg hx, if_neg hy]
       rw [hkw]
       have h3 : w (y.val / 2 : ℕ) ≠ v (x.val / 2 : ℕ) := hw_not_v _ _
       have h4 : w (y.val / 2 : ℕ) ≠ v ((x.val / 2 : ℕ) + 1) := hw_not_v _ _
       simp only [h3, h4, or_false, hw_inj.eq_iff]
       rw [hq_pred _ _ (by omega) (by omega), hq_succ _ _ (by omega) (by omega)]
       omega
   let eIso : antiprismGraph k ≃g G :=
     { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
       map_rel_iff' := fun {x y} => (hanti x y).symm }
   exact (hp.2.2.1 k (by omega)).2 ⟨eIso.symm⟩
 ·
   push Not at hall_w4
   obtain ⟨i0, hi0_ne4⟩ := hall_w4
   obtain ⟨h3, _, h5⟩ := W8 hr hmin hf hk hka hk42 i0 (hall i0) (hall (i0 + 1))
   have hge3 : 3 ≤ Nat.card (G.neighborSet (w i0)) := hmin _
   have hle5 : Nat.card (G.neighborSet (w i0)) ≤ 5 := k7 r hf hk _
   have hinit : Fz r (y7 r a k (i0 + 1)).symm ≤ 11 ∧ (1 / 30 : ℚ) ≤ Kv r (w i0) := by
     have h35 : Nat.card (G.neighborSet (w i0)) = 3 ∨ Nat.card (G.neighborSet (w i0)) = 5 := by omega
     rcases h35 with hd3 | hd5
     · obtain ⟨hfs, hc⟩ := h3 hd3; exact ⟨by omega, hc⟩
     · obtain ⟨hle, hc⟩ := h5 hd5; exact ⟨by omega, hc⟩
   have hprop : ∀ t : ℕ, Fz r (y7 r a k (i0 + 1 + (t : ZMod k))).symm ≤ 11 ∧
       (1 / 30 : ℚ) ≤ Kv r (w (i0 + (t : ZMod k))) := by
     intro t
     induction t with
     | zero => simpa using hinit
     | succ t ih =>
       have hstep := V6 hr hmin hf hk hka hk42 (i0 + (t : ZMod k) + 1)
         (hall _) (hall _) (by simpa [add_assoc, add_comm (1 : ZMod k)] using ih.1)
       refine ⟨?_, ?_⟩
       · simpa [Nat.cast_add, add_assoc, add_comm (1 : ZMod k)] using hstep.1
       · simpa [Nat.cast_add, add_assoc] using hstep.2
   have hw_curv : ∀ j : ZMod k, (1 / 30 : ℚ) ≤ Kv r (w j) := by
     intro j
     have h := (hprop (j - i0).val).2
     rw [natCast_zmod_val, add_sub_cancel] at h
     exact h
   let V0 : Finset (Fin n) := univ.image v
   let W0 : Finset (Fin n) := univ.image w
   have hdisj : Disjoint V0 W0 := by
     rw [disjoint_left]
     intro x hxV hxW
     simp only [V0, W0, Finset.mem_image, mem_univ, true_and] at hxV hxW
     obtain ⟨i, rfl⟩ := hxV
     obtain ⟨j, hj⟩ := hxW
     exact hw_not_v j i hj
   have hsum_V0 : ∑ x ∈ V0, Kv r x = 1 := by
     rw [Finset.sum_image (fun i _ j _ h => hv_inj h)]
     simp_rw [hcurv_v]
     rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
     have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
     field_simp [hkpos]
   have hsum_W0 : (k : ℚ) / 30 ≤ ∑ x ∈ W0, Kv r x := by
     rw [Finset.sum_image (fun i _ j _ h => hw_inj h)]
     calc (k : ℚ) / 30 = ∑ _j : ZMod k, (1 / 30 : ℚ) := by
           rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
       _ ≤ ∑ j : ZMod k, Kv r (w j) := sum_le_sum (fun j _ => hw_curv j)
   have hgb := V7 G r he
   have hsub : ∑ x ∈ V0 ∪ W0, Kv r x ≤ ∑ x : Fin n, Kv r x :=
     Finset.sum_le_univ_sum_of_nonneg (fun x => le_of_lt (hk x))
   rw [sum_union hdisj, hsum_V0, hgb] at hsub
   have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
   linarith
end UniformAndRuns
section MixedBelt
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : EP G.Dart} {a : G.Dart} {k : ℕ}
private lemma e7 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k)
   (hnot_quad : ¬ ∀ j : ZMod k, z0 r a k j = 4) (i : ZMod k)
   (hs1 : z0 r a k (i - 1) = 4) (hs2 : z0 r a k i = 4) :
   (1 / 30 : ℚ) ≤ Kv r (z2 r a k i).snd := by
 classical
 have : NeZero k := ⟨by omega⟩
 have hex : ∃ t : ℕ, z0 r a k (i - (t : ZMod k) - 1) ≠ 4 := by
   push Not at hnot_quad
   obtain ⟨j, hj⟩ := hnot_quad
   refine ⟨(i - 1 - j).val, ?_⟩
   rw [natCast_zmod_val]
   have h1 : i - (i - 1 - j) - 1 = j := by ring
   rwa [h1]
 let t0 := Nat.find hex
 have ht0_ne : z0 r a k (i - (t0 : ZMod k) - 1) ≠ 4 := Nat.find_spec hex
 have ht0_pos : 0 < t0 := by
   by_contra h0
   have htz : t0 = 0 := by omega
   rw [htz, Nat.cast_zero, sub_zero] at ht0_ne
   exact ht0_ne hs1
 have ht0_min : ∀ s < t0, z0 r a k (i - (s : ZMod k) - 1) = 4 := by
   intro s hs
   by_contra hne
   exact Nat.find_min hex hs hne
 let a0 : ZMod k := i - (t0 : ZMod k)
 have ha0_s : z0 r a k a0 = 4 := by
   have h1 := ht0_min (t0 - 1) (by omega)
   have h2 : i - ((t0 - 1 : ℕ) : ZMod k) - 1 = a0 := by
     have hnat : ((t0 - 1 + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
       rw [Nat.sub_add_cancel ht0_pos]
     push_cast at hnat
     dsimp only [a0]; linear_combination -hnat
   rwa [h2] at h1
 have ha0_prev3 : z0 r a k (a0 - 1) = 3 := by
   have hd3 : Nat.card (G.neighborSet (w1 r a k a0)) = 3 :=
     u8 hr hmin hf hk hka hk42 a0 (Or.inl (by omega))
   obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 a0 hd3
   rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
   · exact h
   · omega
   · exact False.elim (ht0_ne h)
 have hb0 : Fz r (w8 r a k a0).symm ≤ 11 :=
   c5 hr hmin hf hk hka hk42 a0 ha0_prev3 ha0_s
 have hwalk : ∀ s : ℕ, s ≤ t0 →
     Fz r (w8 r a k (a0 + (s : ZMod k))).symm ≤ 11 ∧
     (1 ≤ s → (1 / 30 : ℚ) ≤ Kv r (z2 r a k (a0 + (s : ZMod k))).snd) := by
   intro s hs
   induction s with
   | zero =>
     refine ⟨by simpa using hb0, by intro h; omega⟩
   | succ s ih =>
     have ih' := ih (by omega)
     have hs_prev : z0 r a k (a0 + ((s + 1 : ℕ) : ZMod k) - 1) = 4 := by
       have h1 : a0 + ((s + 1 : ℕ) : ZMod k) - 1 = i - ((t0 - (s + 1) : ℕ) : ZMod k) - 1 := by
         have : ((t0 - (s + 1) : ℕ) : ZMod k) + ((s + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
           rw [← Nat.cast_add, Nat.sub_add_cancel hs]
         dsimp only [a0]; linear_combination this
       rw [h1]
       exact ht0_min (t0 - (s + 1)) (by omega)
     have hs_curr : z0 r a k (a0 + ((s + 1 : ℕ) : ZMod k)) = 4 := by
       by_cases hlast : s + 1 = t0
       · have h1 : a0 + ((s + 1 : ℕ) : ZMod k) = i := by
           rw [hlast]; dsimp only [a0]; ring
         rwa [h1]
       · have h1 : a0 + ((s + 1 : ℕ) : ZMod k) = i - ((t0 - (s + 2) : ℕ) : ZMod k) - 1 := by
           have hnat : ((t0 - (s + 2) + (s + 1) + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
             rw [show t0 - (s + 2) + (s + 1) + 1 = t0 by omega]
           push_cast at hnat ⊢
           dsimp only [a0]; linear_combination hnat
         rw [h1]
         exact ht0_min (t0 - (s + 2)) (by omega)
     have hstep := K5 hr hmin hf hk hka hk42 (a0 + ((s + 1 : ℕ) : ZMod k)) hs_prev hs_curr (by
       have h1 : a0 + ((s + 1 : ℕ) : ZMod k) - 1 = a0 + (s : ZMod k) := by push_cast; ring
       rw [h1]; exact ih'.1)
     exact ⟨hstep.1, fun _ => hstep.2⟩
 have hfin := (hwalk t0 le_rfl).2 (by omega)
 have h1 : a0 + (t0 : ZMod k) = i := by dsimp only [a0]; ring
 rwa [h1] at hfin
private lemma f9 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k)
   (hnot_deg4 : ¬ ∀ j : ZMod k, Nat.card (G.neighborSet (w1 r a k j)) = 4) (i : ZMod k)
   (hdi : Nat.card (G.neighborSet (w1 r a k i)) = 4)
   (hdi1 : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4) :
   (1 / 30 : ℚ) ≤ Kv r (z2 r a k i).snd := by
 classical
 have : NeZero k := ⟨by omega⟩
 have hex : ∃ t : ℕ, Nat.card (G.neighborSet (w1 r a k (i - (t : ZMod k) - 1))) ≠ 4 := by
   push Not at hnot_deg4
   obtain ⟨j, hj⟩ := hnot_deg4
   refine ⟨(i - 1 - j).val, ?_⟩
   rw [natCast_zmod_val]
   have h1 : i - (i - 1 - j) - 1 = j := by ring
   rwa [h1]
 let t0 := Nat.find hex
 have ht0_ne : Nat.card (G.neighborSet (w1 r a k (i - (t0 : ZMod k) - 1))) ≠ 4 := Nat.find_spec hex
 have ht0_min : ∀ s < t0, Nat.card (G.neighborSet (w1 r a k (i - (s : ZMod k) - 1))) = 4 := by
   intro s hs
   by_contra hne
   exact Nat.find_min hex hs hne
 let a0 : ZMod k := i - (t0 : ZMod k)
 have ha0_4 : Nat.card (G.neighborSet (w1 r a k a0)) = 4 := by
   by_cases h0 : t0 = 0
   · have : a0 = i := by dsimp only [a0]; rw [h0, Nat.cast_zero, sub_zero]
     rwa [this]
   · have h1 := ht0_min (t0 - 1) (by omega)
     have h2 : i - ((t0 - 1 : ℕ) : ZMod k) - 1 = a0 := by
       have hnat : ((t0 - 1 + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
         rw [Nat.sub_add_cancel (by omega)]
       push_cast at hnat
       dsimp only [a0]; linear_combination -hnat
     rwa [h2] at h1
 have ha0_prev3 : Nat.card (G.neighborSet (w1 r a k (a0 - 1))) = 3 := by
   rcases w7 hmin hf hk hka hk42 (a0 - 1) with h3 | h4
   · exact h3
   · exact False.elim (ht0_ne h4)
 have hb0 : Fz r (y7 r a k a0).symm ≤ 11 :=
   c7 hr hmin hf hk hka hk42 a0 ha0_prev3 ha0_4
 have hdeg_s : ∀ s : ℕ, s ≤ t0 + 1 →
     Nat.card (G.neighborSet (w1 r a k (a0 + (s : ZMod k)))) = 4 := by
   intro s hs
   by_cases hlast : s = t0 + 1
   · have h1 : a0 + (s : ZMod k) = i + 1 := by rw [hlast]; dsimp only [a0]; push_cast; ring
     rwa [h1]
   · by_cases hmid : s = t0
     · have h1 : a0 + (s : ZMod k) = i := by rw [hmid]; dsimp only [a0]; ring
       rwa [h1]
     · have h1 : a0 + (s : ZMod k) = i - ((t0 - s - 1 : ℕ) : ZMod k) - 1 := by
         have hnat : ((t0 - s - 1 + s + 1 : ℕ) : ZMod k) = (t0 : ZMod k) := by
           rw [show t0 - s - 1 + s + 1 = t0 by omega]
         push_cast at hnat
         dsimp only [a0]; linear_combination hnat
       rw [h1]
       exact ht0_min (t0 - s - 1) (by omega)
 have hwalk : ∀ s : ℕ, s ≤ t0 →
     Fz r (y7 r a k (a0 + (s : ZMod k) + 1)).symm ≤ 11 ∧
     (1 / 30 : ℚ) ≤ Kv r (z2 r a k (a0 + (s : ZMod k))).snd := by
   intro s hs
   induction s with
   | zero =>
     have hstep := V6 hr hmin hf hk hka hk42 a0 ha0_4 (by simpa using hdeg_s 1 (by omega)) hb0
     simpa using hstep
   | succ s ih =>
     have ih' := ih (by omega)
     have hstep := V6 hr hmin hf hk hka hk42 (a0 + ((s + 1 : ℕ) : ZMod k))
       (hdeg_s (s + 1) (by omega))
       (by
         have h1 : a0 + ((s + 1 : ℕ) : ZMod k) + 1 = a0 + ((s + 2 : ℕ) : ZMod k) := by push_cast; ring
         rw [h1]; exact hdeg_s (s + 2) (by omega))
       (by
         have h1 : a0 + ((s + 1 : ℕ) : ZMod k) = a0 + (s : ZMod k) + 1 := by push_cast; ring
         rw [h1]; exact ih'.1)
     exact hstep
 have hfin := (hwalk t0 le_rfl).2
 have h1 : a0 + (t0 : ZMod k) = i := by dsimp only [a0]; ring
 rwa [h1] at hfin
private lemma e3 {f1 f2 f3 : ℕ}
   (h1 : 3 ≤ f1) (h2 : 3 ≤ f2) (h3 : 3 ≤ f3)
   (hhas3 : f1 = 3 ∨ f2 = 3 ∨ f3 = 3)
   (hpos : (0 : ℚ) < -1 + 1 / 6 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹) :
   f1 ≤ 5 ∧ f2 ≤ 5 ∧ f3 ≤ 5 ∧
   (1 / 30 : ℚ) ≤ -1 + 1 / 6 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ := by
 have hpair : ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → (0 : ℚ) < -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ →
     a ≤ 5 ∧ b ≤ 5 ∧ (1 / 30 : ℚ) ≤ -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ := by
   intro a b ha hb hp
   have hia : (a : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast ha)
   have hib : (b : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hb)
   have ha5 : a ≤ 5 := by
     by_contra hgt
     have : (a : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ a by omega))
     linarith
   have hb5 : b ≤ 5 := by
     by_contra hgt
     have : (b : ℚ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 6 ≤ b by omega))
     linarith
   refine ⟨ha5, hb5, ?_⟩
   interval_cases a <;> interval_cases b <;> norm_num at hp <;> norm_num
 rcases hhas3 with rfl | rfl | rfl
 · have hp : (0 : ℚ) < -1 / 2 + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ := by norm_num at hpos; linarith
   obtain ⟨hb, hc, hle⟩ := hpair f2 f3 h2 h3 hp
   exact ⟨by omega, hb, hc, by norm_num; linarith⟩
 · have hp : (0 : ℚ) < -1 / 2 + (f1 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ := by norm_num at hpos; linarith
   obtain ⟨ha, hc, hle⟩ := hpair f1 f3 h1 h3 hp
   exact ⟨ha, by omega, hc, by norm_num; linarith⟩
 · have hp : (0 : ℚ) < -1 / 2 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ := by norm_num at hpos; linarith
   obtain ⟨ha, hb, hle⟩ := hpair f1 f2 h1 h2 hp
   exact ⟨ha, hb, by omega, by norm_num; linarith⟩
private lemma a6 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
   (hdj : Nat.card (G.neighborSet (w1 r a k j)) = 3)
   (hsix : z0 r a k (j - 1) = 6 ∨ z0 r a k j = 6)
   (hdegx : Nat.card (G.neighborSet (z2 r a k j).snd) = 3) :
   (1 / 6 : ℚ) ≤ Kv r (z2 r a k j).snd := by
 have hk0 : 0 < k := by omega
 let x := (z2 r a k j).snd
 obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 j hdj
 rcases hsix with hs_prev | hs_curr
 · have hs_j : z0 r a k j = 3 := by
     rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
   have hfst_o : (z2 r a k j).symm.fst = x := rfl
   have hdeg' : Nat.card (G.neighborSet (z2 r a k j).symm.fst) = 3 := hdegx
   obtain ⟨_, _, _, _, hcurv⟩ := w3 r hr (z2 r a k j).symm hdeg'
   have hsz1 : Fz r (z2 r a k j).symm = 6 := by
     rw [w2 hr hmin hf hk hka hk42 j, hs_prev]
   have hsz2 : Fz r (r (z2 r a k j).symm) = 3 := by
     rw [y3, symm_symm, v2 hka j, hs_j]
   have hsz3 : Fz r (r (r (z2 r a k j).symm)) ≤ 6 := by
     let u := r (z2 r a k j).symm
     rw [y3]
     have h3 := (u0 r hs_j).2
     have hp1 : Fp r (z5 r a k j).symm = z2 r a k j := by
       simp [z7, z2]
     rw [hp1] at h3
     have hu_eq : u = (r.symm (z5 r a k j).symm).symm := h3
     have husym_fst : u.symm.fst = w1 r a k (j + 1) := by
       rw [hu_eq, symm_symm, K0 r hr]
       exact g6 hr hka hk0 j
     apply g8 hr hmin hf hk hka hk42 (j + 1) u.symm husym_fst
     intro heq
     have hsnd := congrArg (fun d : G.Dart => d.snd) heq
     rw [g6 hr hka hk0 (j + 1)] at hsnd
     change u.fst = w1 r a k (j + 1 + 1) at hsnd
     have hufst : u.fst = x := g3 r hr (z2 r a k j).symm
     rw [hufst] at hsnd
     exact z6 hr hmin hf hk hka hk42 j ⟨j + 1 + 1, hsnd.symm⟩
   rw [hfst_o, hsz1, hsz2] at hcurv
   have hpos3 : (0 : ℚ) < Fz r (r (r (z2 r a k j).symm)) := by
     exact_mod_cast (show 0 < Fz r (r (r (z2 r a k j).symm)) by
       have := hf (r (r (z2 r a k j).symm)); omega)
   have hinv : (1 / 6 : ℚ) ≤ (Fz r (r (r (z2 r a k j).symm)) : ℚ)⁻¹ := by
     rw [one_div]; exact inv_anti₀ hpos3 (by exact_mod_cast hsz3)
   norm_num at hcurv; linarith
 · have hs_prev : z0 r a k (j - 1) = 3 := by
     rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
   let g := z2 r a k (j - 1)
   have h3 := (u0 r hs_prev).2
   have hp1 : Fp r (z5 r a k (j - 1)).symm = g := by
     simp [z7, g, z2]
   rw [hp1, (w6 hr hmin hf hk hka hk42 j).1 hdj] at h3
   have hrg : r g.symm = (z2 r a k j).symm := h3
   have hfst_g : g.symm.fst = x := by rw [← g3 r hr, hrg]; rfl
   have hdeg' : Nat.card (G.neighborSet g.symm.fst) = 3 := by rw [hfst_g]; exact hdegx
   obtain ⟨_, _, _, _, hcurv⟩ := w3 r hr g.symm hdeg'
   rw [hrg, hfst_g] at hcurv
   have hsz1 : Fz r (z2 r a k j).symm = 3 := by
     rw [w2 hr hmin hf hk hka hk42 j, hs_prev]
   have hsz2 : Fz r (r (z2 r a k j).symm) = 6 := by
     rw [y3, symm_symm, v2 hka j, hs_curr]
   have hszg : Fz r g.symm ≤ 6 := by
     rw [← y3]
     apply g8 hr hmin hf hk hka hk42 (j - 1) (r g)
     · rw [g3 r hr, y4 hr]
     · intro heq
       have h1 : g = (z5 r a k (j - 1 - 1)).symm := by
         apply r.injective
         rw [heq, v1 hka hk0 (j - 1)]
       exact (g4 hr hmin hka hk0 (j - 1)).2 h1
   rw [hsz1, hsz2] at hcurv
   have hposg : (0 : ℚ) < Fz r g.symm := by
     exact_mod_cast (show 0 < Fz r g.symm by have := hf g.symm; omega)
   have hinv : (1 / 6 : ℚ) ≤ (Fz r g.symm : ℚ)⁻¹ := by
     rw [one_div]; exact inv_anti₀ hposg (by exact_mod_cast hszg)
   norm_num at hcurv; linarith
private lemma i5 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k)
   (d6 : G.Dart) (_h6 : Fz r d6 = 6)
   (h5 : Fz r (r (r d6)) = 5)
   (j1 j2 : ZMod k)
   (hdj1 : Nat.card (G.neighborSet (w1 r a k j1)) = 3)
   (hsj1 : z0 r a k (j1 - 1) = 6)
   (h1d : (z2 r a k j1).symm = d6)
   (hdj2 : Nat.card (G.neighborSet (w1 r a k j2)) = 3)
   (hsj2 : z0 r a k j2 = 6)
   (h2d : (z2 r a k j2).symm = r (r (r d6))) : False := by
 have hk0 : 0 < k := by omega
 have hs1_3 : z0 r a k j1 = 3 := by
   obtain ⟨_, _, hc⟩ := u2 hr hf hk hka hk42 j1 hdj1
   rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
 have hs2_3 : z0 r a k (j2 - 1) = 3 := by
   obtain ⟨_, _, hc⟩ := u2 hr hf hk hka hk42 j2 hdj2
   rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
 have h3_1 := (u0 r hs1_3).2
 have hp1_1 : Fp r (z5 r a k j1).symm = z2 r a k j1 := by
   simp [z7, z2]
 rw [hp1_1, z7, h1d] at h3_1
 have hrd6_symm : (r d6).symm = r.symm (z5 r a k j1).symm := by
   have := congrArg SimpleGraph.Dart.symm h3_1; simpa using this
 have hfs_rd6s : Fz r (r d6).symm = 5 := by
   rw [← y3, h5]
 have hfst_rd6s : (r d6).symm.fst = w1 r a k (j1 + 1) := by
   rw [hrd6_symm, K0 r hr]
   exact g6 hr hka hk0 j1
 have hdj1p : Nat.card (G.neighborSet (w1 r a k (j1 + 1))) = 3 := by
   rcases w7 hmin hf hk hka hk42 (j1 + 1) with h3 | h4
   · exact h3
   · exfalso
     have hrinv : r.symm (z5 r a k j1).symm = y8 r a k (j1 + 1) := by
       have h1 : (z5 r a k j1).symm = (z5 r a k ((j1 + 1) - 1)).symm := by rw [add_sub_cancel_right]
       rw [h1]; exact (w6 hr hmin hf hk hka hk42 (j1 + 1)).2 h4
     rw [hrinv] at hrd6_symm
     rw [hrd6_symm] at hfs_rd6s
     have := (w4 hr hf hk hka hk42 (j1 + 1) h4).2.2.2.1
     omega
 have hout_j1p : z2 r a k (j1 + 1) = (r d6).symm := by
   rw [hrd6_symm]
   have h1 : (z5 r a k j1).symm = (z5 r a k ((j1 + 1) - 1)).symm := by rw [add_sub_cancel_right]
   rw [h1]
   exact ((w6 hr hmin hf hk hka hk42 (j1 + 1)).1 hdj1p).symm
 have hs_j1p : z0 r a k (j1 + 1) = 5 := by
   rw [← v2 hka (j1 + 1), hout_j1p, hfs_rd6s]
 have h3_2 := (u0 r hs2_3).2
 have hp1_2 : Fp r (z5 r a k (j2 - 1)).symm = z2 r a k (j2 - 1) := by
   simp [z7, z2]
 rw [hp1_2, (w6 hr hmin hf hk hka hk42 j2).1 hdj2, h2d] at h3_2
 have hout_j2m : (z2 r a k (j2 - 1)).symm = r (r d6) := r.injective h3_2
 have hs_j2m2 : z0 r a k (j2 - 2) = 5 := by
   have h1 := w2 hr hmin hf hk hka hk42 (j2 - 1)
   rw [sub_sub, show (1 : ZMod k) + 1 = 2 by ring] at h1
   rw [← h1, hout_j2m, h5]
 have hdj2m : Nat.card (G.neighborSet (w1 r a k (j2 - 1))) = 3 := by
   apply u8 hr hmin hf hk hka hk42 (j2 - 1)
   right
   rw [sub_sub, show (1 : ZMod k) + 1 = 2 by ring]
   omega
 have hr_j2m : r (z2 r a k (j2 - 1)) = (z5 r a k (j2 - 2)).symm := by
   have h1 := (u2 hr hf hk hka hk42 (j2 - 1) hdj2m).1
   rwa [sub_sub, show (1 : ZMod k) + 1 = 2 by ring] at h1
 have h5cyc := c0 r hs_j1p
 have step1 : Fp r (z5 r a k (j1 + 1)).symm = (r d6).symm := by
   rw [z7, symm_symm, ← z2, hout_j1p]
 have step2 : Fp r (r d6).symm = (z2 r a k (j2 - 1)).symm := by
   rw [z7, symm_symm, hout_j2m]
 have step3 : Fp r (z2 r a k (j2 - 1)).symm = (z5 r a k (j2 - 2)).symm := by
   rw [z7, symm_symm, hr_j2m]
 have step4 : Fp r (z5 r a k (j2 - 2)).symm = z2 r a k (j2 - 2) := by
   simp [z7, z2]
 rw [step1, step2, step3, step4] at h5cyc
 have hfst := congrArg (fun d : G.Dart => d.fst) h5cyc
 rw [k0 r hr] at hfst
 have hsnd : (z5 r a k (j1 + 1)).symm.fst = w1 r a k (j1 + 1 + 1) :=
   g6 hr hka hk0 (j1 + 1)
 exact z6 hr hmin hf hk hka hk42 (j2 - 2) ⟨j1 + 1 + 1, (hfst.trans hsnd).symm⟩
private lemma l1 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (j j' : ZMod k)
   (hsj : z0 r a k j = 6)
   (hdj' : Nat.card (G.neighborSet (w1 r a k j')) = 3)
   (heq : Fp r (r (z2 r a k j).symm) = (z2 r a k j').symm) : False := by
 have hk0 : 0 < k := by omega
 have h6cyc := c9 r hsj
 have step1 : Fp r (z5 r a k j).symm = z2 r a k j := by
   simp [z7, z2]
 have step2 : Fp r (z2 r a k j) = r (z2 r a k j).symm := rfl
 have step4 : Fp r (z2 r a k j').symm = (z5 r a k (j' - 1)).symm := by
   rw [z7, symm_symm]
   exact (u2 hr hf hk hka hk42 j' hdj').1
 have step5 : Fp r (z5 r a k (j' - 1)).symm = z2 r a k (j' - 1) := by
   simp [z7, z2]
 rw [step1, step2, heq, step4, step5] at h6cyc
 have hfst := congrArg (fun d : G.Dart => d.fst) h6cyc
 rw [k0 r hr] at hfst
 have hsnd : (z5 r a k j).symm.fst = w1 r a k (j + 1) := g6 hr hka hk0 j
 exact z6 hr hmin hf hk hka hk42 (j' - 1) ⟨j + 1, (hfst.trans hsnd).symm⟩
private lemma U4 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
   (hsj : z0 r a k j = 6)
   (h5 : Fz r (r (r (z2 r a k j).symm)) = 5) :
   (r (z2 r a k j).symm).snd ∉ Set.range (w1 r a k) := by
 rintro ⟨m, hm⟩
 let d6 := r (z2 r a k j).symm
 have hd6_5 : Fz r d6.symm = 5 := by
   rw [← y3]; exact h5
 have hd6_6 : Fz r (r d6.symm) = 6 := by
   rw [y3, symm_symm]
   dsimp only [d6]
   rw [y3, symm_symm, v2 hka j, hsj]
 have hfst5 : d6.symm.fst = w1 r a k m := hm.symm
 have hfst6 : (r d6.symm).fst = w1 r a k m := (g3 r hr d6.symm).trans hfst5
 have hne56 : d6.symm ≠ r d6.symm := fun h => by rw [h, hd6_6] at hd6_5; omega
 have hne5d : d6.symm ≠ z5 r a k m := fun h => by
   rw [h, w0 hka m] at hd6_5; omega
 have hne6d : r d6.symm ≠ z5 r a k m := fun h => by
   rw [h, w0 hka m] at hd6_6; omega
 classical
 let S : Finset G.Dart := {d6.symm, r d6.symm, z5 r a k m}
 have hcard : S.card = 3 := by
   simp only [S]
   rw [Finset.card_insert_of_notMem, Finset.card_pair hne6d]
   simp [hne56, hne5d]
 have hle := k6 r hf (w1 r a k m) S (by
   intro x hx
   simp only [S, mem_insert, mem_singleton] at hx
   rcases hx with rfl | rfl | rfl
   · exact hfst5
   · exact hfst6
   · rfl)
 have hsum : ∑ x ∈ S, (Fz r x : ℚ)⁻¹ = 1 / 5 + 1 / 6 + (k : ℚ)⁻¹ := by
   simp only [S]
   rw [Finset.sum_insert, Finset.sum_pair hne6d, hd6_5, hd6_6, w0 hka m]
   · norm_num; ring
   · simp [hne56, hne5d]
 rw [hcard, hsum] at hle
 have hdeg : (3 : ℚ) ≤ Nat.card (G.neighborSet (w1 r a k m)) := by exact_mod_cast hmin _
 have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
 have hinvk : (k : ℚ)⁻¹ ≤ 1 / 42 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq
 have hpos := hk (w1 r a k m)
 linarith
private lemma Z0 {f1 f2 : ℕ} (h1 : 3 ≤ f1) (h2 : 3 ≤ f2)
   (hp : (0 : ℚ) < -1 + 1 / 6 + 1 / 5 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹) :
   f1 = 3 ∧ f2 = 3 := by
 have hi1 : (f1 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h1)
 have hi2 : (f2 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h2)
 constructor
 · by_contra hne
   have : (f1 : ℚ)⁻¹ ≤ 1 / 4 := by
     rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f1 by omega))
   linarith
 · by_contra hne
   have : (f2 : ℚ)⁻¹ ≤ 1 / 4 := by
     rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f2 by omega))
   linarith
private lemma K6 {f : ℕ} (hf : 3 ≤ f)
   (hp : (0 : ℚ) < -1 / 2 + 1 / 6 + 1 / 5 + (f : ℚ)⁻¹) :
   f ≤ 7 ∧
   (f = 7 → (1 / 105 : ℚ) ≤ -1 / 2 + 1 / 6 + 1 / 5 + (f : ℚ)⁻¹) ∧
   (f = 6 → (1 / 30 : ℚ) ≤ -1 / 2 + 1 / 6 + 1 / 5 + (f : ℚ)⁻¹) ∧
   (f ≤ 5 → (1 / 15 : ℚ) ≤ -1 / 2 + 1 / 6 + 1 / 5 + (f : ℚ)⁻¹) := by
 have hf7 : f ≤ 7 := by
   by_contra hgt
   have : (f : ℚ)⁻¹ ≤ 1 / 8 := by
     rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ f by omega))
   linarith
 refine ⟨hf7, ?_, ?_, ?_⟩
 · rintro rfl; norm_num
 · rintro rfl; norm_num
 · intro h5; interval_cases f <;> norm_num
private lemma W5 {f : ℕ} (hf : 3 ≤ f)
   (hp : (0 : ℚ) < -1 + 1 / 3 + 1 / 3 + 1 / 5 + (f : ℚ)⁻¹) :
   f ≤ 7 ∧
   (f = 7 → (1 / 105 : ℚ) ≤ -1 + 1 / 3 + 1 / 3 + 1 / 5 + (f : ℚ)⁻¹) ∧
   (f = 5 → (1 / 15 : ℚ) ≤ -1 + 1 / 3 + 1 / 3 + 1 / 5 + (f : ℚ)⁻¹) ∧
   (f ≤ 4 → (7 / 60 : ℚ) ≤ -1 + 1 / 3 + 1 / 3 + 1 / 5 + (f : ℚ)⁻¹) := by
 have hf7 : f ≤ 7 := by
   by_contra hgt
   have : (f : ℚ)⁻¹ ≤ 1 / 8 := by
     rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ f by omega))
   linarith
 refine ⟨hf7, ?_, ?_, ?_⟩
 · rintro rfl; norm_num
 · rintro rfl; norm_num
 · intro h4; interval_cases f <;> norm_num
private lemma c8 {f1 f2 f3 f4 : ℕ}
   (h1 : 3 ≤ f1) (h2 : 3 ≤ f2) (h3 : 3 ≤ f3) (h4 : 3 ≤ f4)
   (hp : (0 : ℚ) < -3 / 2 + 1 / 5 + (f1 : ℚ)⁻¹ + (f2 : ℚ)⁻¹ + (f3 : ℚ)⁻¹ + (f4 : ℚ)⁻¹) :
   f1 = 3 ∧ f2 = 3 ∧ f3 = 3 ∧ f4 = 3 := by
 have hi1 : (f1 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h1)
 have hi2 : (f2 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h2)
 have hi3 : (f3 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h3)
 have hi4 : (f4 : ℚ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h4)
 refine ⟨?_, ?_, ?_, ?_⟩
 · by_contra hne
   have : (f1 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f1 by omega))
   linarith
 · by_contra hne
   have : (f2 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f2 by omega))
   linarith
 · by_contra hne
   have : (f3 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f3 by omega))
   linarith
 · by_contra hne
   have : (f4 : ℚ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ f4 by omega))
   linarith
private lemma g5 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
   (P : α → Prop) [DecidablePred P] (f : α → β) :
   ∑ x : β, (univ.filter (fun i : α => P i ∧ f i = x)).card =
     (univ.filter P).card := by
 have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ.filter P)
   (t := (univ : Finset β)) (fun _ _ => mem_univ _)
 rw [h1]
 apply sum_congr rfl
 intro x _
 congr 1
 ext i
 simp
private def isQ (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
 Nat.card (G.neighborSet (w1 r a k i)) = 3 ∧
 z0 r a k (i - 1) = 4 ∧ z0 r a k i = 4
private def isW (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
 Nat.card (G.neighborSet (w1 r a k i)) = 4 ∧
 Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4
private def isS (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
 Nat.card (G.neighborSet (w1 r a k i)) = 3 ∧
 (z0 r a k (i - 1) = 6 ∨ z0 r a k i = 6)
private def isT (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
 Nat.card (G.neighborSet (w1 r a k i)) = 4 ∧
 Nat.card (G.neighborSet (w1 r a k (i + 1))) = 3 ∧
 z0 r a k (i + 1) = 6
private def isE (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Prop :=
 Nat.card (G.neighborSet (w1 r a k i)) = 3 ∧
 ¬ (z0 r a k (i - 1) = 4 ∧ z0 r a k i = 4) ∧
 ¬ (z0 r a k (i - 1) = 6 ∨ z0 r a k i = 6)
private def U2 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (m : ZMod k) : Prop :=
 Nat.card (G.neighborSet (w1 r a k (m - 1))) = 4 ∧
 Nat.card (G.neighborSet (w1 r a k m)) = 3 ∧
 z0 r a k (m - 1) = 3 ∧ z0 r a k m = 5
private def V5 (r : EP G.Dart) (a : G.Dart) (k : ℕ) (j : ZMod k) : Prop :=
 Nat.card (G.neighborSet (w1 r a k (j - 1))) = 4 ∧
 Nat.card (G.neighborSet (w1 r a k j)) = 3 ∧
 z0 r a k j = 6 ∧
 Nat.card (G.neighborSet (z2 r a k j).snd) = 4 ∧
 Fz r (r (r (z2 r a k j).symm)) = 5
private noncomputable def tgt (r : EP G.Dart) (a : G.Dart) (k : ℕ) (i : ZMod k) : Fin n := by
 classical
 exact if Nat.card (G.neighborSet (w1 r a k i)) = 4 then
   if Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4 then
     (z2 r a k i).snd
   else if z0 r a k (i + 1) = 6 then
     (z2 r a k (i + 1)).snd
   else
     w1 r a k (i + 1)
 else if z0 r a k (i - 1) = 4 ∧ z0 r a k i = 4 then
   (z2 r a k i).snd
 else if z0 r a k (i - 1) = 6 ∨ z0 r a k i = 6 then
   (z2 r a k i).snd
 else
   w1 r a k i
private noncomputable def q9 (r : EP G.Dart) (a : G.Dart) (k : ℕ) [NeZero k] (x : Fin n) : ℚ := by
 classical
 exact
   ((univ.filter (fun i : ZMod k => tgt r a k i = x)).card : ℚ) * (1 / 41)
   - ((univ.filter (fun m : ZMod k => U2 r a k m ∧ w1 r a k m = x)).card : ℚ) * (19 / 1230)
   + ((univ.filter (fun m : ZMod k => U2 r a k m ∧ w1 r a k (m + 1) = x)).card : ℚ) * (11 / 1230)
   + ((univ.filter (fun m : ZMod k => U2 r a k m ∧ (z2 r a k m).snd = x)).card : ℚ) * (8 / 1230)
   - ((univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)).card : ℚ) * (20 / 1230)
   + ((univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)).card : ℚ) * (10 / 1230)
   + ((univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)).card : ℚ) * (10 / 1230)
private lemma U5 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i m : ZMod k)
   (htm : tgt r a k i = w1 r a k m) :
   (i = m ∧ isE r a k m) ∨
   (i + 1 = m ∧ isE r a k m ∧ Nat.card (G.neighborSet (w1 r a k i)) = 4) := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 unfold tgt at htm
 split_ifs at htm with h4 h4' h6 hq hs
 · exact False.elim (z6 hr hmin hf hk hka hk42 i ⟨m, htm.symm⟩)
 · exact False.elim (z6 hr hmin hf hk hka hk42 (i + 1) ⟨m, htm.symm⟩)
 · right
   have him : i + 1 = m := hv_inj htm
   have hsi : z0 r a k i = 3 := (w4 hr hf hk hka hk42 i h4).2.2.1
   have hdm : Nat.card (G.neighborSet (w1 r a k m)) = 3 := by
     rw [← him]
     rcases w7 hmin hf hk hka hk42 (i + 1) with h3 | h4''
     · exact h3
     · exact False.elim (h4' h4'')
   have hsm1 : z0 r a k (m - 1) = 3 := by rw [← him, add_sub_cancel_right]; exact hsi
   have hsm2 : z0 r a k m ≠ 6 := by rw [← him]; exact h6
   refine ⟨him, ⟨hdm, by omega, by omega⟩, h4⟩
 · exact False.elim (z6 hr hmin hf hk hka hk42 i ⟨m, htm.symm⟩)
 · exact False.elim (z6 hr hmin hf hk hka hk42 i ⟨m, htm.symm⟩)
 · left
   have him : i = m := hv_inj htm
   subst him
   have hdi : Nat.card (G.neighborSet (w1 r a k i)) = 3 := by
     rcases w7 hmin hf hk hka hk42 i with h3 | h4''
     · exact h3
     · exact False.elim (h4 h4'')
   exact ⟨rfl, ⟨hdi, hq, hs⟩⟩
private lemma Z1
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hout : tgt r a k i ∉ Set.range (w1 r a k)) :
   (isQ r a k i ∧ tgt r a k i = (z2 r a k i).snd) ∨
   (isW r a k i ∧ tgt r a k i = (z2 r a k i).snd) ∨
   (isS r a k i ∧ tgt r a k i = (z2 r a k i).snd) ∨
   (isT r a k i ∧ tgt r a k i = (z2 r a k (i + 1)).snd) := by
 classical
 by_cases h4 : Nat.card (G.neighborSet (w1 r a k i)) = 4
 · by_cases h4' : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 4
   · right; left
     exact ⟨⟨h4, h4'⟩, by unfold tgt; rw [if_pos h4, if_pos h4']⟩
   · by_cases h6 : z0 r a k (i + 1) = 6
     · right; right; right
       have hd3 : Nat.card (G.neighborSet (w1 r a k (i + 1))) = 3 := by
         rcases w7 hmin hf hk hka hk42 (i + 1) with h3 | h4''
         · exact h3
         · exact False.elim (h4' h4'')
       exact ⟨⟨h4, hd3, h6⟩, by unfold tgt; rw [if_pos h4, if_neg h4', if_pos h6]⟩
     · exfalso; apply hout; refine ⟨i + 1, ?_⟩
       unfold tgt; rw [if_pos h4, if_neg h4', if_neg h6]
 · have hd3 : Nat.card (G.neighborSet (w1 r a k i)) = 3 := by
     rcases w7 hmin hf hk hka hk42 i with h3 | h4''
     · exact h3
     · exact False.elim (h4 h4'')
   by_cases hq : z0 r a k (i - 1) = 4 ∧ z0 r a k i = 4
   · left
     exact ⟨⟨hd3, hq.1, hq.2⟩, by unfold tgt; rw [if_neg h4, if_pos hq]⟩
   · by_cases hs : z0 r a k (i - 1) = 6 ∨ z0 r a k i = 6
     · right; right; left
       exact ⟨⟨hd3, hs⟩, by unfold tgt; rw [if_neg h4, if_neg hq, if_pos hs]⟩
     · exfalso; apply hout; refine ⟨i, ?_⟩
       unfold tgt; rw [if_neg h4, if_neg hq, if_neg hs]
private lemma q2 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i : ZMod k)
   (hT : isT r a k i) :
   isS r a k (i + 1) ∧
   (z2 r a k (i + 1)).snd = (z2 r a k i).snd ∧
   r (z2 r a k i).symm = (z2 r a k (i + 1)).symm ∧
   Fz r (z2 r a k i).symm = 3 ∧
   Fz r (z2 r a k (i + 1)).symm = 3 ∧
   Fz r (r (z2 r a k (i + 1)).symm) = 6 := by
 obtain ⟨h4, hd3, h6⟩ := hT
 have hsi : z0 r a k i = 3 := (w4 hr hf hk hka hk42 i h4).2.2.1
 have h3 := (u0 r hsi).2
 have hp1 : Fp r (z5 r a k i).symm = z2 r a k i := by
   simp [z7, z2]
 have hrinv : r.symm (z5 r a k i).symm = z2 r a k (i + 1) := by
   have h1 : (z5 r a k i).symm = (z5 r a k ((i + 1) - 1)).symm := by rw [add_sub_cancel_right]
   rw [h1]; exact (w6 hr hmin hf hk hka hk42 (i + 1)).1 hd3
 rw [hp1, hrinv] at h3
 have hr_eq : r (z2 r a k i).symm = (z2 r a k (i + 1)).symm := h3
 have hsnd : (z2 r a k (i + 1)).snd = (z2 r a k i).snd := by
   have := congrArg (fun d : G.Dart => d.fst) hr_eq
   rw [g3 r hr] at this; exact this.symm
 have hsz1 : Fz r (z2 r a k i).symm = 3 := by
   rw [w2 hr hmin hf hk hka hk42 i]
   exact (w4 hr hf hk hka hk42 i h4).2.1
 have hsz2 : Fz r (z2 r a k (i + 1)).symm = 3 := by
   rw [w2 hr hmin hf hk hka hk42 (i + 1), add_sub_cancel_right]
   exact hsi
 have hsz3 : Fz r (r (z2 r a k (i + 1)).symm) = 6 := by
   rw [y3, symm_symm, v2 hka (i + 1), h6]
 exact ⟨⟨hd3, Or.inr h6⟩, hsnd, hr_eq, hsz1, hsz2, hsz3⟩
private lemma U7 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
   (hS : isS r a k j) :
   ∃ d6 d3 : G.Dart, d6.fst = (z2 r a k j).snd ∧ d3.fst = (z2 r a k j).snd ∧
     Fz r d6 = 6 ∧ Fz r d3 = 3 ∧
     ((z0 r a k (j - 1) = 6 ∧ d6 = (z2 r a k j).symm ∧ d3 = r d6) ∨
      (z0 r a k j = 6 ∧ d6 = r (z2 r a k j).symm ∧ d3 = (z2 r a k j).symm)) := by
 obtain ⟨hd3, hs6⟩ := hS
 obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 j hd3
 rcases hs6 with hprev | hcurr
 · have hj3 : z0 r a k j = 3 := by rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
   refine ⟨(z2 r a k j).symm, r (z2 r a k j).symm, rfl, g3 r hr _, ?_, ?_,
     Or.inl ⟨hprev, rfl, rfl⟩⟩
   · rw [w2 hr hmin hf hk hka hk42 j, hprev]
   · rw [y3, symm_symm, v2 hka j, hj3]
 · have hprev3 : z0 r a k (j - 1) = 3 := by rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
   refine ⟨r (z2 r a k j).symm, (z2 r a k j).symm, g3 r hr _, rfl, ?_, ?_,
     Or.inr ⟨hcurr, rfl, rfl⟩⟩
   · rw [y3, symm_symm, v2 hka j, hcurr]
   · rw [w2 hr hmin hf hk hka hk42 j, hprev3]
private lemma V3 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (m : ZMod k)
   (hA : U2 r a k m) :
   (z2 r a k (m - 1)).snd = (z2 r a k m).snd ∧
   r (z2 r a k (m - 1)).symm = (z2 r a k m).symm ∧
   Fz r (z2 r a k (m - 1)).symm = 3 ∧
   Fz r (z2 r a k m).symm = 3 ∧
   Fz r (r (z2 r a k m).symm) = 5 := by
 obtain ⟨h4, h3, hs3, hs5⟩ := hA
 have htri := (u0 r hs3).2
 have hp1 : Fp r (z5 r a k (m - 1)).symm = z2 r a k (m - 1) := by
   simp [z7, z2]
 rw [hp1, (w6 hr hmin hf hk hka hk42 m).1 h3] at htri
 have hr_eq : r (z2 r a k (m - 1)).symm = (z2 r a k m).symm := htri
 have hsnd : (z2 r a k (m - 1)).snd = (z2 r a k m).snd := by
   have := congrArg (fun d : G.Dart => d.fst) hr_eq
   rw [g3 r hr] at this; exact this
 have hsz1 : Fz r (z2 r a k (m - 1)).symm = 3 := by
   rw [w2 hr hmin hf hk hka hk42 (m - 1)]
   exact (w4 hr hf hk hka hk42 (m - 1) h4).2.1
 have hsz2 : Fz r (z2 r a k m).symm = 3 := by
   rw [w2 hr hmin hf hk hka hk42 m, hs3]
 have hsz3 : Fz r (r (z2 r a k m).symm) = 5 := by
   rw [y3, symm_symm, v2 hka m, hs5]
 exact ⟨hsnd, hr_eq, hsz1, hsz2, hsz3⟩
private lemma m9 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (j : ZMod k)
   (hB : V5 r a k j) :
   Fz r (r (z2 r a k j).symm).symm = 5 ∧
   Fz r (Fp r (r (z2 r a k j).symm)) = 6 ∧
   (y7 r a k (j - 1)).fst = (z2 r a k (j - 2)).snd ∧
   (y8 r a k (j - 1)).symm.fst = (z2 r a k (j - 2)).snd ∧
   r (z2 r a k (j - 2)).symm = (y8 r a k (j - 1)).symm ∧
   r (y8 r a k (j - 1)).symm = y7 r a k (j - 1) ∧
   Fz r (y8 r a k (j - 1)).symm = 3 ∧
   Fz r (y7 r a k (j - 1)) = 3 ∧
   Fz r (r (y7 r a k (j - 1))) = 5 := by
 obtain ⟨h4, h3, hs6, hdx4, h5⟩ := hB
 have hT : isT r a k (j - 1) := ⟨h4, by rwa [sub_add_cancel], by rwa [sub_add_cancel]⟩
 obtain ⟨_, hsnd_eq, hr_eq, _, _, hsz3⟩ := q2 hr hmin hf hk hka hk42 (j - 1) hT
 rw [sub_add_cancel] at hsnd_eq hr_eq hsz3
 have hd6_5 : Fz r (r (z2 r a k j).symm).symm = 5 := by
   rw [← y3]; exact h5
 have hd6_6 : Fz r (Fp r (r (z2 r a k j).symm)) = 6 := by
   rw [w5]; exact hsz3
 have hper : r (r (r (r (z2 r a k (j - 1)).symm))) = (z2 r a k (j - 1)).symm := by
   have hfst : (z2 r a k (j - 1)).symm.fst = (z2 r a k j).snd := hsnd_eq.symm
   have hd4' : Nat.card (G.neighborSet (z2 r a k (j - 1)).symm.fst) = 4 := by
     rw [hfst]; exact hdx4
   exact (u1 r hr (z2 r a k (j - 1)).symm hd4').1
 rw [hr_eq] at hper
 have hts := j9 hr hmin hf hk hka hk42 (j - 1) h4
 have htsym_eq : (y7 r a k (j - 1)).symm = r (r (z2 r a k j).symm) :=
   r.injective (hts.2.2.2.2.1.trans hper.symm)
 have hsz_rt : Fz r (r (y7 r a k (j - 1))) = 5 := by
   rw [y3, htsym_eq, h5]
 have hmid := v3 hr hmin hf hk hka hk42 (j - 1) h4
 have hsub2 : j - 1 - 1 = j - 2 := by ring
 rw [hsub2] at hts hmid
 have hsz_m : Fz r (y8 r a k (j - 1)).symm = 3 := by
   rw [← hmid.1, w5, v2 hka (j - 2)]
   have h1 := (w4 hr hf hk hka hk42 (j - 1) h4).2.1
   rwa [hsub2] at h1
 exact ⟨hd6_5, hd6_6, hts.2.1, hmid.2, hmid.1, hts.2.2.2.1, hsz_m, hts.1, hsz_rt⟩
private lemma l5 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
   (hQi : isQ r a k i) (hWj : isW r a k j) :
   (z2 r a k i).snd ≠ (z2 r a k j).snd := by
 classical
 have : NeZero k := ⟨by omega⟩
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 obtain ⟨_, hi1, hi2⟩ := hQi
 obtain ⟨hj1, hj2⟩ := hWj
 intro heq
 have hqi1 := j6 hr hmin hf hk hka hk42 (i - 1) hi1
 have hqi2 := j6 hr hmin hf hk hka hk42 i hi2
 rw [sub_add_cancel] at hqi1
 have htj2 := j9 hr hmin hf hk hka hk42 (j + 1) hj2
 rw [add_sub_cancel_right] at htj2
 have hmidj := v3 hr hmin hf hk hka hk42 (j + 1) hj2
 rw [add_sub_cancel_right] at hmidj
 have hne_q : (z2 r a k i).symm ≠ w8 r a k i := by
   intro h; have := congrArg (fun d : G.Dart => d.snd) h
   change (z2 r a k i).fst = (w8 r a k i).snd at this
   rw [y4 hr, hqi2.2.2.1] at this
   exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
 have hle4 := q4 r hf hk (z2 r a k i).snd
   (z2 r a k i).symm (w8 r a k i) rfl hqi2.2.1 hne_q hqi1.2.2.2.2.2 hqi2.1
 let DQ : Finset G.Dart := {(z2 r a k i).symm, w8 r a k i}
 let DW : Finset G.Dart := {(z2 r a k j).symm, (y8 r a k (j + 1)).symm, y7 r a k (j + 1)}
 have hDQ2 : DQ.card = 2 := Finset.card_pair hne_q
 have hDW3 : DW.card = 3 := by
   have h12 : (z2 r a k j).symm ≠ (y8 r a k (j + 1)).symm := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k j).fst = (y8 r a k (j + 1)).fst at this
     rw [y4 hr, k1 hr] at this
     have := hv_inj this
     have h10 : (1 : ZMod k) = 0 := by linear_combination -this
     have hv := congrArg ZMod.val h10
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
   have h13 : (z2 r a k j).symm ≠ y7 r a k (j + 1) := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k j).fst = (y7 r a k (j + 1)).snd at this
     rw [y4 hr, htj2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (j + 1) ⟨j, this⟩
   have h23 : (y8 r a k (j + 1)).symm ≠ y7 r a k (j + 1) := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (j + 1)).fst = (y7 r a k (j + 1)).snd at this
     rw [k1 hr, htj2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (j + 1) ⟨j + 1, this⟩
   simp only [DW]; rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
 have hszW : ∀ d ∈ DW, Fz r d = 3 := by
   intro d hd; simp only [DW, mem_insert, mem_singleton] at hd
   rcases hd with rfl | rfl | rfl
   · rw [w2 hr hmin hf hk hka hk42 j]
     exact (w4 hr hf hk hka hk42 j hj1).2.1
   · rw [← hmidj.1, w5, v2 hka j]
     exact (w4 hr hf hk hka hk42 j hj1).2.2.1
   · exact htj2.1
 have hdisj : Disjoint DQ DW := by
   rw [disjoint_left]; intro d hdQ hdW
   have h3 := hszW d hdW
   simp only [DQ, mem_insert, mem_singleton] at hdQ
   rcases hdQ with rfl | rfl
   · rw [hqi1.2.2.2.2.2] at h3; omega
   · rw [hqi2.1] at h3; omega
 have hsub : DQ ∪ DW ⊆ univ.filter (fun d : G.Dart => d.fst = (z2 r a k i).snd) := by
   intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
   simp only [mem_union, DQ, DW, mem_insert, mem_singleton] at hd
   rcases hd with (rfl | rfl) | (rfl | rfl | rfl)
   · rfl
   · exact hqi2.2.1
   · exact heq.symm
   · exact hmidj.2.trans heq.symm
   · exact htj2.2.1.trans heq.symm
 have hcard5 : 5 ≤ Nat.card (G.neighborSet (z2 r a k i).snd) := by
   rw [← k4]
   calc 5 = DQ.card + DW.card := by omega
     _ = (DQ ∪ DW).card := (card_union_of_disjoint hdisj).symm
     _ ≤ _ := card_le_card hsub
 omega
private lemma l2 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
   (hQi : isQ r a k i) (hSj : isS r a k j) :
   (z2 r a k i).snd ≠ (z2 r a k j).snd := by
 classical
 obtain ⟨_, hi1, hi2⟩ := hQi
 intro heq
 have hqi1 := j6 hr hmin hf hk hka hk42 (i - 1) hi1
 have hqi2 := j6 hr hmin hf hk hka hk42 i hi2
 rw [sub_add_cancel] at hqi1
 obtain ⟨d6, d3, h6fst, h3fst, h6sz, h3sz, _⟩ := U7 hr hmin hf hk hka hk42 j hSj
 have hne_q : (z2 r a k i).symm ≠ w8 r a k i := by
   intro h; have := congrArg (fun d : G.Dart => d.snd) h
   change (z2 r a k i).fst = (w8 r a k i).snd at this
   rw [y4 hr, hqi2.2.2.1] at this
   exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
 have hle3 := Y8 r hf hk (z2 r a k i).snd
   (z2 r a k i).symm (w8 r a k i) d6
   rfl hqi2.2.1 (h6fst.trans heq.symm)
   hne_q (fun h => by rw [h, h6sz] at hqi1; omega) (fun h => by rw [h, h6sz] at hqi2; omega)
   hqi1.2.2.2.2.2 hqi2.1 h6sz
 let S4 : Finset G.Dart := {(z2 r a k i).symm, w8 r a k i, d6, d3}
 have hcard4 : S4.card = 4 := by
   have h13 : (z2 r a k i).symm ≠ d6 := fun h => by rw [h, h6sz] at hqi1; omega
   have h14 : (z2 r a k i).symm ≠ d3 := fun h => by rw [h, h3sz] at hqi1; omega
   have h23 : w8 r a k i ≠ d6 := fun h => by rw [h, h6sz] at hqi2; omega
   have h24 : w8 r a k i ≠ d3 := fun h => by rw [h, h3sz] at hqi2; omega
   have h34 : d6 ≠ d3 := fun h => by rw [h, h3sz] at h6sz; omega
   simp only [S4]
   rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
   · simp [h23, h24]
   · simp [hne_q, h13, h14]
 have hge4 : 4 ≤ Nat.card (G.neighborSet (z2 r a k i).snd) := by
   rw [← k4, ← hcard4]; apply card_le_card
   intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
   simp only [S4, mem_insert, mem_singleton] at hd
   rcases hd with rfl | rfl | rfl | rfl
   · rfl
   · exact hqi2.2.1
   · exact h6fst.trans heq.symm
   · exact h3fst.trans heq.symm
 omega
private lemma l4 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) (i j : ZMod k)
   (hWi : isW r a k i) (hSj : isS r a k j) :
   (z2 r a k i).snd ≠ (z2 r a k j).snd := by
 classical
 have : NeZero k := ⟨by omega⟩
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 obtain ⟨hi1, hi2⟩ := hWi
 intro heq
 obtain ⟨d6, _, h6fst, _, h6sz, _, h6cases⟩ := U7 hr hmin hf hk hka hk42 j hSj
 have hle4 := Y4 r hf hk (z2 r a k i).snd d6 (h6fst.trans heq.symm) h6sz
 have hti1 := j9 hr hmin hf hk hka hk42 i hi1
 have hti2 := j9 hr hmin hf hk hka hk42 (i + 1) hi2
 rw [add_sub_cancel_right] at hti2
 have hmidi := v3 hr hmin hf hk hka hk42 (i + 1) hi2
 rw [add_sub_cancel_right] at hmidi
 have hsz_o : Fz r (z2 r a k i).symm = 3 := hti1.2.2.2.2.2
 have hsz_m : Fz r (y8 r a k (i + 1)).symm = 3 := by
   rw [← hmidi.1, w5, v2 hka i]
   exact (w4 hr hf hk hka hk42 i hi1).2.2.1
 have hsz_t : Fz r (y7 r a k (i + 1)) = 3 := hti2.1
 have hge4 : 4 ≤ Nat.card (G.neighborSet (z2 r a k i).snd) := by
   let S4 : Finset G.Dart := {(z2 r a k i).symm, (y8 r a k (i + 1)).symm, y7 r a k (i + 1), d6}
   have h12 : (z2 r a k i).symm ≠ (y8 r a k (i + 1)).symm := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i).fst = (y8 r a k (i + 1)).fst at this
     rw [y4 hr, k1 hr] at this
     have := hv_inj this
     have h10 : (1 : ZMod k) = 0 := by linear_combination -this
     have hv := congrArg ZMod.val h10
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
   have h13 : (z2 r a k i).symm ≠ y7 r a k (i + 1) := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i).fst = (y7 r a k (i + 1)).snd at this
     rw [y4 hr, hti2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨i, this⟩
   have h23 : (y8 r a k (i + 1)).symm ≠ y7 r a k (i + 1) := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (i + 1)).fst = (y7 r a k (i + 1)).snd at this
     rw [k1 hr, hti2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨i + 1, this⟩
   have h14 : (z2 r a k i).symm ≠ d6 := fun h => by rw [h, h6sz] at hsz_o; omega
   have h24 : (y8 r a k (i + 1)).symm ≠ d6 := fun h => by rw [h, h6sz] at hsz_m; omega
   have h34 : y7 r a k (i + 1) ≠ d6 := fun h => by rw [h, h6sz] at hsz_t; omega
   have hcard4 : S4.card = 4 := by
     simp only [S4]
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
     · simp [h23, h24]
     · simp [h12, h13, h14]
   rw [← k4, ← hcard4]; apply card_le_card
   intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
   simp only [S4, mem_insert, mem_singleton] at hd
   rcases hd with rfl | rfl | rfl | rfl
   · rfl
   · exact hmidi.2
   · exact hti2.2.1
   · exact h6fst.trans heq.symm
 have hd4 : Nat.card (G.neighborSet (z2 r a k i).snd) = 4 := by omega
 have hfst_t : (y7 r a k i).symm.fst = (z2 r a k i).snd := hti1.2.2.1
 have hd4' : Nat.card (G.neighborSet (y7 r a k i).symm.fst) = 4 := by rw [hfst_t]; exact hd4
 have ⟨_, _, hfilt⟩ := v8 r hr (y7 r a k i).symm
 rw [hd4'] at hfilt
 have hmem : d6 ∈ univ.filter (fun e : G.Dart => e.fst = (y7 r a k i).symm.fst) :=
   mem_filter.mpr ⟨mem_univ d6, (h6fst.trans heq.symm).trans hfst_t.symm⟩
 rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
 obtain ⟨t, ht, hdt⟩ := hmem
 have hr1 : r (y7 r a k i).symm = (z2 r a k i).symm := hti1.2.2.2.2.1
 have hr2 : r (z2 r a k i).symm = (y8 r a k (i + 1)).symm := hmidi.1
 have hr3 : r (y8 r a k (i + 1)).symm = y7 r a k (i + 1) := hti2.2.2.2.1
 have hd6_eq : d6 = (y7 r a k i).symm := by
   interval_cases t
   · exact hdt.symm
   · exfalso; simp only [Function.iterate_one, hr1] at hdt; rw [← hdt, hsz_o] at h6sz; omega
   · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq, hr1, hr2] at hdt
     rw [← hdt, hsz_m] at h6sz; omega
   · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq, hr1, hr2, hr3] at hdt
     rw [← hdt, hsz_t] at h6sz; omega
 obtain ⟨hper, _, _⟩ := u1 r hr (y7 r a k i).symm hd4'
 rw [hr1, hr2, hr3] at hper
 rcases h6cases with ⟨_, h6o, _⟩ | ⟨_, h6ro, _⟩
 · have h1 : (z2 r a k j).symm = (y7 r a k i).symm := h6o.symm.trans hd6_eq
   have hsnd := congrArg (fun d : G.Dart => d.snd) h1
   change (z2 r a k j).fst = (y7 r a k i).fst at hsnd
   rw [y4 hr, hti1.2.1] at hsnd
   exact z6 hr hmin hf hk hka hk42 (i - 1) ⟨j, hsnd⟩
 · have h1 : (z2 r a k j).symm = y7 r a k (i + 1) :=
     r.injective (h6ro.symm.trans (hd6_eq.trans hper.symm))
   have hsnd := congrArg (fun d : G.Dart => d.snd) h1
   change (z2 r a k j).fst = (y7 r a k (i + 1)).snd at hsnd
   rw [y4 hr, hti2.2.2.1] at hsnd
   exact z6 hr hmin hf hk hka hk42 (i + 1) ⟨j, hsnd⟩
private lemma K1 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k] (x : Fin n) :
   open Classical in
   (univ.filter (fun m : ZMod k => U2 r a k m ∧ (z2 r a k m).snd = x)).card +
   (univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)).card ≤
   (univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 5)).card := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 let SA := univ.filter (fun m : ZMod k => U2 r a k m ∧ (z2 r a k m).snd = x)
 let SB := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)
 let D5 := univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 5)
 let fA : ZMod k → G.Dart := fun m => r (z2 r a k m).symm
 let fB : ZMod k → G.Dart := fun j => r (y7 r a k (j - 1))
 have hinjA : Set.InjOn fA (SA : Set (ZMod k)) := by
   intro m1 _ m2 _ h
   have h1 : (z2 r a k m1).symm = (z2 r a k m2).symm := r.injective h
   have := congrArg (fun d : G.Dart => d.snd) h1
   change (z2 r a k m1).fst = (z2 r a k m2).fst at this
   rw [y4 hr, y4 hr] at this; exact hv_inj this
 have hinjB : Set.InjOn fB (SB : Set (ZMod k)) := by
   intro j1 _ j2 _ h
   have h1 : y7 r a k (j1 - 1) = y7 r a k (j2 - 1) := r.injective h
   have h2 : y8 r a k (j1 - 1) = y8 r a k (j2 - 1) := (Fp r).injective h1
   have := congrArg (fun d : G.Dart => d.fst) h2
   rw [k1 hr, k1 hr] at this
   have := hv_inj this; linear_combination this
 have hdisj : Disjoint (SA.image fA) (SB.image fB) := by
   rw [disjoint_left]; intro d hdA hdB
   simp only [Finset.mem_image] at hdA hdB
   obtain ⟨m, _, rfl⟩ := hdA; obtain ⟨j, hj, hfeq⟩ := hdB
   have hdj : V5 r a k j := (mem_filter.mp hj).2.1
   have h1 : y7 r a k (j - 1) = (z2 r a k m).symm := r.injective hfeq
   have hts := j9 hr hmin hf hk hka hk42 (j - 1) hdj.1
   have hsnd := congrArg (fun d : G.Dart => d.snd) h1
   rw [hts.2.2.1] at hsnd
   change (z2 r a k (j - 1)).snd = (z2 r a k m).fst at hsnd
   rw [y4 hr] at hsnd
   exact z6 hr hmin hf hk hka hk42 (j - 1) ⟨m, hsnd.symm⟩
 have hsub : SA.image fA ∪ SB.image fB ⊆ D5 := by
   intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
   simp only [mem_union, Finset.mem_image] at hd
   rcases hd with ⟨m, hm, rfl⟩ | ⟨j, hj, rfl⟩
   · have ⟨hmA, hmx⟩ := (mem_filter.mp hm).2
     have hda := V3 hr hmin hf hk hka hk42 m hmA
     exact ⟨(g3 r hr _).trans hmx, hda.2.2.2.2⟩
   · have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
     have hdb := m9 hr hmin hf hk hka hk42 j hjB
     exact ⟨(g3 r hr _).trans (hdb.2.2.1.trans hjx), hdb.2.2.2.2.2.2.2.2⟩
 calc SA.card + SB.card
     = (SA.image fA).card + (SB.image fB).card := by
         rw [Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB]
   _ = (SA.image fA ∪ SB.image fB).card := (card_union_of_disjoint hdisj).symm
   _ ≤ D5.card := card_le_card hsub
private lemma l0 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k] (x : Fin n) :
   open Classical in
   (univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)).card ≤
   (univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 6)).card := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 let SB1 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)
 let D6 := univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 6)
 let f6 : ZMod k → G.Dart := fun j => Fp r (r (z2 r a k j).symm)
 have hinj : Set.InjOn f6 (SB1 : Set (ZMod k)) := by
   intro j1 _ j2 _ h
   have h1 : Fp r (z2 r a k j1) = Fp r (z2 r a k j2) :=
     (Fp r).injective h
   have h2 : z2 r a k j1 = z2 r a k j2 := (Fp r).injective h1
   have := congrArg (fun d : G.Dart => d.fst) h2
   rw [y4 hr, y4 hr] at this; exact hv_inj this
 rw [← Finset.card_image_of_injOn hinj]
 apply card_le_card
 intro d hd; simp only [Finset.mem_image] at hd
 obtain ⟨j, hj, rfl⟩ := hd
 have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
 have hdb := m9 hr hmin hf hk hka hk42 j hjB
 rw [mem_filter]
 exact ⟨mem_univ _, (k0 r hr _).trans hjx, hdb.2.1⟩
private lemma f0 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k] (m : ZMod k) :
   q9 r a k (w1 r a k m) ≤ Kv r (w1 r a k m) - (k : ℚ)⁻¹ := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 let x := w1 r a k m
 let F := univ.filter (fun i : ZMod k => tgt r a k i = x)
 let FA0 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k j = x)
 let FA1 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k (j + 1) = x)
 let FA2 := univ.filter (fun j : ZMod k => U2 r a k j ∧ (z2 r a k j).snd = x)
 let FB0 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)
 let FB1 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)
 let FB2 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)
 change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
   (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
   (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
   (FB2.card : ℚ) * (10 / 1230) ≤ Kv r (w1 r a k m) - (k : ℚ)⁻¹
 have hFA2_0 : FA2 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro i hi
   exact z6 hr hmin hf hk hka hk42 i ⟨m, (mem_filter.mp hi).2.2.symm⟩
 have hFB0_0 : FB0 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro i hi
   exact z6 hr hmin hf hk hka hk42 i ⟨m, (mem_filter.mp hi).2.2.symm⟩
 have hFB1_0 : FB1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro j hj
   have ⟨hjB, hjm⟩ := (mem_filter.mp hj).2
   exact U4 hr hmin hf hk hka hk42 j hjB.2.2.1 hjB.2.2.2.2 ⟨m, hjm.symm⟩
 have hFB2_0 : FB2 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro j hj
   exact z6 hr hmin hf hk hka hk42 (j - 2) ⟨m, (mem_filter.mp hj).2.2.symm⟩
 rw [hFA2_0, hFB0_0, hFB1_0, hFB2_0]
 simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, sub_zero]
 have hFsub2 : F ⊆ {m, m - 1} := by
   intro i hi; simp only [mem_insert, mem_singleton]
   rcases U5 hr hmin hf hk hka hk42 i m (mem_filter.mp hi).2 with ⟨rfl, _⟩ | ⟨h1, _, _⟩
   · left; rfl
   · right; linear_combination h1
 have hF_le2 : F.card ≤ 2 := (card_le_card hFsub2).trans Finset.card_le_two
 by_cases hAm : U2 r a k m
 · have hFA0_eq : FA0 = {m} := by
     ext i; simp only [FA0, x, mem_filter, mem_univ, true_and, mem_singleton]
     exact ⟨fun h => hv_inj h.2, by rintro rfl; exact ⟨hAm, rfl⟩⟩
   have hFA1_0 : FA1 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro i hi
     have ⟨hAi, him⟩ := (mem_filter.mp hi).2
     have hi_eq : i = m - 1 := by have := hv_inj him; linear_combination this
     rw [hi_eq] at hAi; have := hAm.1; have := hAi.2.1; omega
   rw [hFA0_eq, hFA1_0, Finset.card_singleton, Finset.card_empty]
   obtain ⟨_, hcurv, _⟩ := u2 hr hf hk hka hk42 m hAm.2.1
   rw [hcurv, hAm.2.2.1, hAm.2.2.2]
   have hF2q : (F.card : ℚ) ≤ 2 := by exact_mod_cast hF_le2
   norm_num; linarith
 · have hFA0_0 : FA0 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro i hi
     have ⟨hAi, him⟩ := (mem_filter.mp hi).2
     rw [hv_inj him] at hAi; exact hAm hAi
   rw [hFA0_0, Finset.card_empty]
   by_cases hAm1 : U2 r a k (m - 1)
   · have hFA1_eq : FA1 = {m - 1} := by
       ext i; simp only [FA1, x, mem_filter, mem_univ, true_and, mem_singleton]
       constructor
       · intro h; have := hv_inj h.2; linear_combination this
       · rintro rfl; exact ⟨hAm1, by ring⟩
     have hF_le1 : F.card ≤ 1 := by
       have hsub : F ⊆ {m} := by
         intro i hi; rw [mem_singleton]
         rcases U5 hr hmin hf hk hka hk42 i m (mem_filter.mp hi).2 with ⟨rfl, _⟩ | ⟨h1, _, hdeg4⟩
         · rfl
         · exfalso; have hi_eq : i = m - 1 := by linear_combination h1
           rw [hi_eq] at hdeg4; have := hAm1.2.1; omega
       exact (card_le_card hsub).trans (by simp)
     rw [hFA1_eq, Finset.card_singleton]
     have hs_prev : z0 r a k (m - 1) = 5 := hAm1.2.2.2
     have hdm : Nat.card (G.neighborSet (w1 r a k m)) = 3 :=
       u8 hr hmin hf hk hka hk42 m (Or.inr (by omega))
     obtain ⟨_, hcurv, hcases⟩ := u2 hr hf hk hka hk42 m hdm
     have hs_curr : z0 r a k m = 3 := by
       rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
     rw [hcurv, hs_prev, hs_curr]
     have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
     norm_num; linarith
   · have hFA1_0 : FA1 = ∅ := by
       rw [eq_empty_iff_forall_notMem]; intro i hi
       have ⟨hAi, him⟩ := (mem_filter.mp hi).2
       have hi_eq : i = m - 1 := by have := hv_inj him; linear_combination this
       rw [hi_eq] at hAi; exact hAm1 hAi
     rw [hFA1_0, Finset.card_empty]
     simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
     by_cases hFempty : F = ∅
     · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]
       rcases w7 hmin hf hk hka hk42 m with hd3 | hd4
       · obtain ⟨_, hcurv, hcases⟩ := u2 hr hf hk hka hk42 m hd3
         set s1 := z0 r a k (m - 1); set s2 := z0 r a k m
         have hs1 : 3 ≤ s1 := hf _; have hs2 : 3 ≤ s2 := hf _
         rcases hcases with ⟨h13, h26⟩ | ⟨h23, h16⟩ | ⟨h14, h24⟩
         · rw [hcurv, h13]; interval_cases s2 <;> norm_num <;> linarith
         · rw [hcurv, h23]; interval_cases s1 <;> norm_num <;> linarith
         · rw [hcurv, h14, h24]; norm_num; linarith
       · rw [(w4 hr hf hk hka hk42 m hd4).2.2.2.2]; ring_nf; rfl
     · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
       have hmE : isE r a k m := by
         rcases U5 hr hmin hf hk hka hk42 i0 m (mem_filter.mp hi0).2 with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
       obtain ⟨_, hcurv, hcases⟩ := u2 hr hf hk hka hk42 m hmE.1
       set s1 := z0 r a k (m - 1); set s2 := z0 r a k m
       have hs1 : 3 ≤ s1 := hf _; have hs2 : 3 ≤ s2 := hf _
       have hF2q : (F.card : ℚ) ≤ 2 := by exact_mod_cast hF_le2
       rcases hcases with ⟨h13, h26⟩ | ⟨h23, h16⟩ | ⟨h14, h24⟩
       · have h25 : s2 ≤ 5 := by have := hmE.2.2; omega
         by_cases hs2_5 : s2 = 5
         · have hF_le1 : F.card ≤ 1 := by
             have hsub : F ⊆ {m} := by
               intro i hi; rw [mem_singleton]
               rcases U5 hr hmin hf hk hka hk42 i m (mem_filter.mp hi).2 with ⟨rfl, _⟩ | ⟨h1, _, hdeg4⟩
               · rfl
               · exfalso; have hi_eq : i = m - 1 := by linear_combination h1
                 rw [hi_eq] at hdeg4; exact hAm ⟨hdeg4, hmE.1, h13, hs2_5⟩
             exact (card_le_card hsub).trans (by simp)
           have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
           rw [hcurv, h13, hs2_5]; norm_num; linarith
         · have h24' : s2 ≤ 4 := by omega
           rw [hcurv, h13]; interval_cases s2 <;> norm_num <;> linarith
       · have h15 : s1 ≤ 5 := by have := hmE.2.2; omega
         by_cases hs1_5 : s1 = 5
         · have hd3_m1 : Nat.card (G.neighborSet (w1 r a k (m - 1))) = 3 :=
             u8 hr hmin hf hk hka hk42 (m - 1) (Or.inl (by omega))
           have hF_le1 : F.card ≤ 1 := by
             have hsub : F ⊆ {m} := by
               intro i hi; rw [mem_singleton]
               rcases U5 hr hmin hf hk hka hk42 i m (mem_filter.mp hi).2 with ⟨rfl, _⟩ | ⟨h1, _, hdeg4⟩
               · rfl
               · exfalso; have hi_eq : i = m - 1 := by linear_combination h1
                 rw [hi_eq] at hdeg4; omega
             exact (card_le_card hsub).trans (by simp)
           have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
           rw [hcurv, h23, hs1_5]; norm_num; linarith
         · have h14' : s1 ≤ 4 := by omega
           rw [hcurv, h23]; interval_cases s1 <;> norm_num <;> linarith
       · exact False.elim (hmE.2.1 ⟨h14, h24⟩)
private lemma f8 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k]
   (hnot_quad : ¬ ∀ j : ZMod k, z0 r a k j = 4)
   (x : Fin n) (hxV : x ∉ Set.range (w1 r a k))
   (i0 : ZMod k) (ht0 : tgt r a k i0 = x) (hQ0 : isQ r a k i0) :
   q9 r a k x ≤ Kv r x := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 let F := univ.filter (fun i : ZMod k => tgt r a k i = x)
 let FA0 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k j = x)
 let FA1 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k (j + 1) = x)
 let FA2 := univ.filter (fun j : ZMod k => U2 r a k j ∧ (z2 r a k j).snd = x)
 let FB0 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)
 let FB1 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)
 let FB2 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)
 change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
   (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
   (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
   (FB2.card : ℚ) * (10 / 1230) ≤ Kv r x
 have hFA0_0 : FA0 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (mem_filter.mp hm).2.2⟩
 have hFA1_0 : FA1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (mem_filter.mp hm).2.2⟩
 have hx0 : (z2 r a k i0).snd = x := by
   rcases Z1 hmin hf hk hka hk42 i0 (ht0 ▸ hxV) with ⟨_, h⟩ | ⟨hW, _⟩ | ⟨hS, _⟩ | ⟨hT, _⟩
   · exact h.symm.trans ht0
   · exact False.elim (by have := hQ0.1; have := hW.1; omega)
   · exact False.elim (by have := hQ0.2.1; have := hQ0.2.2; rcases hS.2 with h | h <;> omega)
   · exact False.elim (by have := hQ0.1; have := hT.1; omega)
 have hqi1 := j6 hr hmin hf hk hka hk42 (i0 - 1) hQ0.2.1
 have hqi2 := j6 hr hmin hf hk hka hk42 i0 hQ0.2.2
 rw [sub_add_cancel] at hqi1
 have hne_q : (z2 r a k i0).symm ≠ w8 r a k i0 := by
   intro h; have := congrArg (fun d : G.Dart => d.snd) h
   change (z2 r a k i0).fst = (w8 r a k i0).snd at this
   rw [y4 hr, hqi2.2.2.1] at this
   exact z6 hr hmin hf hk hka hk42 (i0 + 1) ⟨i0, this⟩
 have hle4 := q4 r hf hk x (z2 r a k i0).symm (w8 r a k i0)
   hx0 (hqi2.2.1.trans hx0) hne_q hqi1.2.2.2.2.2 hqi2.1
 have hF_le1 : F.card ≤ 1 := by
   have hsub : F ⊆ {i0} := by
     intro i hi; rw [mem_singleton]
     have hti : tgt r a k i = x := (mem_filter.mp hi).2
     rcases Z1 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQi, hxi⟩ | ⟨hWi, hxi⟩ | ⟨hSi, hxi⟩ | ⟨hTi, hxi⟩
     · by_contra hne
       exact l6 hr hmin hf hk hka hk42 hne hQi.2.1 hQi.2.2 hQ0.2.1 hQ0.2.2 ((hxi.symm.trans hti).trans hx0.symm)
     · exact False.elim (l5 hr hmin hf hk hka hk42 i0 i hQ0 hWi (hx0.trans (hxi.symm.trans hti).symm))
     · exact False.elim (l2 hr hmin hf hk hka hk42 i0 i hQ0 hSi (hx0.trans (hxi.symm.trans hti).symm))
     · exact False.elim (l2 hr hmin hf hk hka hk42 i0 (i + 1) hQ0
         (q2 hr hmin hf hk hka hk42 i hTi).1 (hx0.trans (hxi.symm.trans hti).symm))
   exact (card_le_card hsub).trans (by simp)
 have hFA2_0 : FA2 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm
   have ⟨hmA, hmx⟩ := (mem_filter.mp hm).2
   have hda := V3 hr hmin hf hk hka hk42 m hmA
   have hne_o : (z2 r a k (m - 1)).symm ≠ (z2 r a k m).symm := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k (m - 1)).fst = (z2 r a k m).fst at this
     rw [y4 hr, y4 hr] at this
     have := hv_inj this
     have h10 : (1 : ZMod k) = 0 := by linear_combination -this
     have hv := congrArg ZMod.val h10
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
   let D5 : Finset G.Dart := {(z2 r a k i0).symm, w8 r a k i0,
     (z2 r a k (m - 1)).symm, (z2 r a k m).symm, r (z2 r a k m).symm}
   have hcard5 : D5.card = 5 := by
     have h13 : (z2 r a k i0).symm ≠ (z2 r a k (m - 1)).symm := fun h => by
       have := hqi1.2.2.2.2.2; rw [h, hda.2.2.1] at this; omega
     have h14 : (z2 r a k i0).symm ≠ (z2 r a k m).symm := fun h => by
       have := hqi1.2.2.2.2.2; rw [h, hda.2.2.2.1] at this; omega
     have h15 : (z2 r a k i0).symm ≠ r (z2 r a k m).symm := fun h => by
       have := hqi1.2.2.2.2.2; rw [h, hda.2.2.2.2] at this; omega
     have h23 : w8 r a k i0 ≠ (z2 r a k (m - 1)).symm := fun h => by
       have := hqi2.1; rw [h, hda.2.2.1] at this; omega
     have h24 : w8 r a k i0 ≠ (z2 r a k m).symm := fun h => by
       have := hqi2.1; rw [h, hda.2.2.2.1] at this; omega
     have h25 : w8 r a k i0 ≠ r (z2 r a k m).symm := fun h => by
       have := hqi2.1; rw [h, hda.2.2.2.2] at this; omega
     have h35 : (z2 r a k (m - 1)).symm ≠ r (z2 r a k m).symm := fun h => by
       have := hda.2.2.1; rw [h, hda.2.2.2.2] at this; omega
     have h45 : (z2 r a k m).symm ≠ r (z2 r a k m).symm := fun h => by
       have := hda.2.2.2.1; rw [h, hda.2.2.2.2] at this; omega
     simp only [D5]
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
       Finset.card_insert_of_notMem, Finset.card_pair h45]
     · simp [hne_o, h35]
     · simp [h23, h24, h25]
     · simp [hne_q, h13, h14, h15]
   have hge5 : 5 ≤ Nat.card (G.neighborSet x) := by
     rw [← k4, ← hcard5]; apply card_le_card
     intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
     simp only [D5, mem_insert, mem_singleton] at hd
     rcases hd with rfl | rfl | rfl | rfl | rfl
     · exact hx0
     · exact hqi2.2.1.trans hx0
     · exact hda.1.trans hmx
     · exact hmx
     · exact (g3 r hr _).trans hmx
   omega
 have hFB1_0 : FB1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro j hj
   have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
   have hdb := m9 hr hmin hf hk hka hk42 j hjB
   let d6 := Fp r (r (z2 r a k j).symm)
   let d5 := (r (z2 r a k j).symm).symm
   have hd6_sz : Fz r d6 = 6 := hdb.2.1
   have hd5_sz : Fz r d5 = 5 := hdb.1
   have hle3 := Y8 r hf hk x (z2 r a k i0).symm (w8 r a k i0) d6
     hx0 (hqi2.2.1.trans hx0) ((k0 r hr _).trans hjx)
     hne_q (fun h => by have := hqi1.2.2.2.2.2; rw [h, hd6_sz] at this; omega)
     (fun h => by have := hqi2.1; rw [h, hd6_sz] at this; omega)
     hqi1.2.2.2.2.2 hqi2.1 hd6_sz
   let D4 : Finset G.Dart := {(z2 r a k i0).symm, w8 r a k i0, d6, d5}
   have hcard4 : D4.card = 4 := by
     have h13 : (z2 r a k i0).symm ≠ d6 := fun h => by have := hqi1.2.2.2.2.2; rw [h, hd6_sz] at this; omega
     have h14 : (z2 r a k i0).symm ≠ d5 := fun h => by have := hqi1.2.2.2.2.2; rw [h, hd5_sz] at this; omega
     have h23 : w8 r a k i0 ≠ d6 := fun h => by have := hqi2.1; rw [h, hd6_sz] at this; omega
     have h24 : w8 r a k i0 ≠ d5 := fun h => by have := hqi2.1; rw [h, hd5_sz] at this; omega
     have h34 : d6 ≠ d5 := fun h => by rw [h, hd5_sz] at hd6_sz; omega
     simp only [D4]
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
     · simp [h23, h24]
     · simp [hne_q, h13, h14]
   have hge4 : 4 ≤ Nat.card (G.neighborSet x) := by
     rw [← k4, ← hcard4]; apply card_le_card
     intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
     simp only [D4, mem_insert, mem_singleton] at hd
     rcases hd with rfl | rfl | rfl | rfl
     · exact hx0
     · exact hqi2.2.1.trans hx0
     · exact (k0 r hr _).trans hjx
     · exact hjx
   omega
 have hFB2_0 : FB2 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro j hj
   have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
   have hdb := m9 hr hmin hf hk hka hk42 j hjB
   have hts := j9 hr hmin hf hk hka hk42 (j - 1) hjB.1
   have hne_mt : (y8 r a k (j - 1)).symm ≠ y7 r a k (j - 1) := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (j - 1)).fst = (y7 r a k (j - 1)).snd at this
     rw [k1 hr, hts.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (j - 1) ⟨j - 1, this⟩
   let D5 : Finset G.Dart := {(z2 r a k i0).symm, w8 r a k i0,
     (y8 r a k (j - 1)).symm, y7 r a k (j - 1), r (y7 r a k (j - 1))}
   have hcard5 : D5.card = 5 := by
     have h13 : (z2 r a k i0).symm ≠ (y8 r a k (j - 1)).symm := fun h => by
       have := hqi1.2.2.2.2.2; rw [h, hdb.2.2.2.2.2.2.1] at this; omega
     have h14 : (z2 r a k i0).symm ≠ y7 r a k (j - 1) := fun h => by
       have := hqi1.2.2.2.2.2; rw [h, hdb.2.2.2.2.2.2.2.1] at this; omega
     have h15 : (z2 r a k i0).symm ≠ r (y7 r a k (j - 1)) := fun h => by
       have := hqi1.2.2.2.2.2; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
     have h23 : w8 r a k i0 ≠ (y8 r a k (j - 1)).symm := fun h => by
       have := hqi2.1; rw [h, hdb.2.2.2.2.2.2.1] at this; omega
     have h24 : w8 r a k i0 ≠ y7 r a k (j - 1) := fun h => by
       have := hqi2.1; rw [h, hdb.2.2.2.2.2.2.2.1] at this; omega
     have h25 : w8 r a k i0 ≠ r (y7 r a k (j - 1)) := fun h => by
       have := hqi2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
     have h35 : (y8 r a k (j - 1)).symm ≠ r (y7 r a k (j - 1)) := fun h => by
       have := hdb.2.2.2.2.2.2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
     have h45 : y7 r a k (j - 1) ≠ r (y7 r a k (j - 1)) := fun h => by
       have := hdb.2.2.2.2.2.2.2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
     simp only [D5]
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
       Finset.card_insert_of_notMem, Finset.card_pair h45]
     · simp [hne_mt, h35]
     · simp [h23, h24, h25]
     · simp [hne_q, h13, h14, h15]
   have hge5 : 5 ≤ Nat.card (G.neighborSet x) := by
     rw [← k4, ← hcard5]; apply card_le_card
     intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
     simp only [D5, mem_insert, mem_singleton] at hd
     rcases hd with rfl | rfl | rfl | rfl | rfl
     · exact hx0
     · exact hqi2.2.1.trans hx0
     · exact hdb.2.2.2.1.trans hjx
     · exact hdb.2.2.1.trans hjx
     · exact (g3 r hr _).trans (hdb.2.2.1.trans hjx)
   omega
 rw [hFA0_0, hFA1_0, hFA2_0, hFB1_0, hFB2_0]
 simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
 have hc : (1 / 30 : ℚ) ≤ Kv r x := by
   rw [← hx0]; exact e7 hr hmin hf hk hka hk42 hnot_quad i0 hQ0.2.1 hQ0.2.2
 have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
 have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := by positivity
 linarith
private lemma e8 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k]
   (hnot_deg4 : ¬ ∀ j : ZMod k, Nat.card (G.neighborSet (w1 r a k j)) = 4)
   (x : Fin n) (hxV : x ∉ Set.range (w1 r a k))
   (i0 : ZMod k) (ht0 : tgt r a k i0 = x) (hW0 : isW r a k i0) :
   q9 r a k x ≤ Kv r x := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 let F := univ.filter (fun i : ZMod k => tgt r a k i = x)
 let FA0 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k j = x)
 let FA1 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k (j + 1) = x)
 let FA2 := univ.filter (fun j : ZMod k => U2 r a k j ∧ (z2 r a k j).snd = x)
 let FB0 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)
 let FB1 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)
 let FB2 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)
 change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
   (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
   (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
   (FB2.card : ℚ) * (10 / 1230) ≤ Kv r x
 have hFA0_0 : FA0 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (mem_filter.mp hm).2.2⟩
 have hFA1_0 : FA1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (mem_filter.mp hm).2.2⟩
 have hx0 : (z2 r a k i0).snd = x := by
   rcases Z1 hmin hf hk hka hk42 i0 (ht0 ▸ hxV) with ⟨hQ0, _⟩ | ⟨_, h⟩ | ⟨hS0, _⟩ | ⟨hT0, _⟩
   · exact False.elim (by have := hW0.1; have := hQ0.1; omega)
   · exact h.symm.trans ht0
   · exact False.elim (by have := hW0.1; have := hS0.1; omega)
   · exact False.elim (by have := hW0.2; have := hT0.2.1; omega)
 have hF_le1 : F.card ≤ 1 := by
   have hsub : F ⊆ {i0} := by
     intro i hi; rw [mem_singleton]
     have hti : tgt r a k i = x := (mem_filter.mp hi).2
     rcases Z1 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQi, hxi⟩ | ⟨hWi, hxi⟩ | ⟨hSi, hxi⟩ | ⟨hTi, hxi⟩
     · exact False.elim (l5 hr hmin hf hk hka hk42 i i0 hQi hW0 ((hxi.symm.trans hti).trans hx0.symm))
     · by_contra hne
       exact l7 hr hmin hf hk hka hk42 hne hWi.1 hWi.2 hW0.1 hW0.2 ((hxi.symm.trans hti).trans hx0.symm)
     · exact False.elim (l4 hr hmin hf hk hka hk42 i0 i hW0 hSi (hx0.trans (hxi.symm.trans hti).symm))
     · exact False.elim (l4 hr hmin hf hk hka hk42 i0 (i + 1) hW0
         (q2 hr hmin hf hk hka hk42 i hTi).1 (hx0.trans (hxi.symm.trans hti).symm))
   exact (card_le_card hsub).trans (by simp)
 have hti2 := j9 hr hmin hf hk hka hk42 (i0 + 1) hW0.2
 rw [add_sub_cancel_right] at hti2
 have hmidi := v3 hr hmin hf hk hka hk42 (i0 + 1) hW0.2
 rw [add_sub_cancel_right] at hmidi
 let DW : Finset G.Dart := {(z2 r a k i0).symm, (y8 r a k (i0 + 1)).symm, y7 r a k (i0 + 1)}
 have hDW3 : DW.card = 3 := by
   have h12 : (z2 r a k i0).symm ≠ (y8 r a k (i0 + 1)).symm := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i0).fst = (y8 r a k (i0 + 1)).fst at this
     rw [y4 hr, k1 hr] at this
     have := hv_inj this
     have h10 : (1 : ZMod k) = 0 := by linear_combination -this
     have hv := congrArg ZMod.val h10
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
   have h13 : (z2 r a k i0).symm ≠ y7 r a k (i0 + 1) := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k i0).fst = (y7 r a k (i0 + 1)).snd at this
     rw [y4 hr, hti2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (i0 + 1) ⟨i0, this⟩
   have h23 : (y8 r a k (i0 + 1)).symm ≠ y7 r a k (i0 + 1) := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (i0 + 1)).fst = (y7 r a k (i0 + 1)).snd at this
     rw [k1 hr, hti2.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (i0 + 1) ⟨i0 + 1, this⟩
   simp only [DW]; rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
 have hDW_fst : ∀ d ∈ DW, d.fst = x := by
   intro d hd; simp only [DW, mem_insert, mem_singleton] at hd
   rcases hd with rfl | rfl | rfl
   · exact hx0
   · exact hmidi.2.trans hx0
   · exact hti2.2.1.trans hx0
 have hDW_sz : ∀ d ∈ DW, Fz r d = 3 := by
   intro d hd; simp only [DW, mem_insert, mem_singleton] at hd
   rcases hd with rfl | rfl | rfl
   · rw [w2 hr hmin hf hk hka hk42 i0]
     exact (w4 hr hf hk hka hk42 i0 hW0.1).2.1
   · rw [← hmidi.1, w5, v2 hka i0]
     exact (w4 hr hf hk hka hk42 i0 hW0.1).2.2.1
   · exact hti2.1
 have hFB1_0 : FB1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro j hj
   have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
   have hdb := m9 hr hmin hf hk hka hk42 j hjB
   let d6 := Fp r (r (z2 r a k j).symm)
   let d5 := (r (z2 r a k j).symm).symm
   have hd6_sz : Fz r d6 = 6 := hdb.2.1
   have hd5_sz : Fz r d5 = 5 := hdb.1
   have hle4 := Y4 r hf hk x d6 ((k0 r hr _).trans hjx) hd6_sz
   have hdisj : Disjoint DW {d6, d5} := by
     rw [disjoint_left]; intro d hdW hd56
     have h3 := hDW_sz d hdW
     simp only [mem_insert, mem_singleton] at hd56
     rcases hd56 with rfl | rfl
     · rw [hd6_sz] at h3; omega
     · rw [hd5_sz] at h3; omega
   have hne56 : d6 ≠ d5 := fun h => by rw [h, hd5_sz] at hd6_sz; omega
   have hge5 : 5 ≤ Nat.card (G.neighborSet x) := by
     rw [← k4]
     calc 5 = DW.card + ({d6, d5} : Finset G.Dart).card := by rw [hDW3, Finset.card_pair hne56]
       _ = (DW ∪ {d6, d5}).card := (card_union_of_disjoint hdisj).symm
       _ ≤ _ := by
         apply card_le_card; intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
         simp only [mem_union, mem_insert, mem_singleton] at hd
         rcases hd with h | rfl | rfl
         · exact hDW_fst d h
         · exact (k0 r hr _).trans hjx
         · exact hjx
   omega
 let D5 := univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 5)
 have hD5_le1 : D5.card ≤ 1 := by
   by_contra hgt
   have h1lt : 1 < D5.card := by omega
   obtain ⟨d1, hd1, d2, hd2, h12⟩ := Finset.one_lt_card.mp h1lt
   have ⟨hf1, hs1⟩ := (mem_filter.mp hd1).2
   have ⟨hf2, hs2⟩ := (mem_filter.mp hd2).2
   have hle := k6 r hf x {d1, d2} (by
     intro d hd; simp only [mem_insert, mem_singleton] at hd
     rcases hd with rfl | rfl <;> assumption)
   rw [Finset.card_pair h12, Finset.sum_pair h12, hs1, hs2] at hle
   have hdisj : Disjoint DW {d1, d2} := by
     rw [disjoint_left]; intro d hdW hd5
     have h3 := hDW_sz d hdW
     simp only [mem_insert, mem_singleton] at hd5
     rcases hd5 with rfl | rfl <;> omega
   have hge5 : 5 ≤ Nat.card (G.neighborSet x) := by
     rw [← k4]
     calc 5 = DW.card + ({d1, d2} : Finset G.Dart).card := by rw [hDW3, Finset.card_pair h12]
       _ = (DW ∪ {d1, d2}).card := (card_union_of_disjoint hdisj).symm
       _ ≤ _ := by
         apply card_le_card; intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
         simp only [mem_union, mem_insert, mem_singleton] at hd
         rcases hd with h | rfl | rfl
         · exact hDW_fst d h
         · exact hf1
         · exact hf2
   have hdegq : (5 : ℚ) ≤ Nat.card (G.neighborSet x) := by exact_mod_cast hge5
   have hpos := hk x
   linarith
 have hAB_le1 : FA2.card + FB2.card ≤ 1 := (K1 hr hmin hf hk hka hk42 x).trans hD5_le1
 rw [hFA0_0, hFA1_0, hFB1_0]
 simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
 have hc : (1 / 30 : ℚ) ≤ Kv r x := by
   rw [← hx0]; exact f9 hr hmin hf hk hka hk42 hnot_deg4 i0 hW0.1 hW0.2
 have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
 have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
 have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
 have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := by positivity
 linarith
private lemma a5 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k]
   (x : Fin n) (hxV : x ∉ Set.range (w1 r a k))
   (hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i)
   (hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i)
   (d6 : G.Dart) (h6fst : d6.fst = x) (h6sz : Fz r d6 = 6)
   (hdx3 : Nat.card (G.neighborSet x) = 3) :
   q9 r a k x ≤ Kv r x := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 let F := univ.filter (fun i : ZMod k => tgt r a k i = x)
 let FA0 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k j = x)
 let FA1 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k (j + 1) = x)
 let FA2 := univ.filter (fun j : ZMod k => U2 r a k j ∧ (z2 r a k j).snd = x)
 let FB0 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)
 let FB1 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)
 let FB2 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)
 let D6 := univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 6)
 change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
   (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
   (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
   (FB2.card : ℚ) * (10 / 1230) ≤ Kv r x
 have hF_ST : ∀ i ∈ F, (isS r a k i ∧ (z2 r a k i).snd = x) ∨
     (isT r a k i ∧ (z2 r a k (i + 1)).snd = x) := by
   intro i hi
   have hti : tgt r a k i = x := (mem_filter.mp hi).2
   rcases Z1 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQ, _⟩ | ⟨hW, _⟩ | ⟨hS, hx⟩ | ⟨hT, hx⟩
   · exact False.elim (hnoQ i hti hQ)
   · exact False.elim (hnoW i hti hW)
   · exact Or.inl ⟨hS, hx.symm.trans hti⟩
   · exact Or.inr ⟨hT, hx.symm.trans hti⟩
 have hFA0_0 : FA0 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (mem_filter.mp hm).2.2⟩
 have hFA1_0 : FA1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (mem_filter.mp hm).2.2⟩
 have hFB0_0 : FB0 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro j hj
   have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
   have := hjB.2.2.2.1; rw [hjx] at this; omega
 have hFA2_0 : FA2 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm
   have ⟨hmA, hmx⟩ := (mem_filter.mp hm).2
   have hda := V3 hr hmin hf hk hka hk42 m hmA
   have hne_o : (z2 r a k (m - 1)).symm ≠ (z2 r a k m).symm := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (z2 r a k (m - 1)).fst = (z2 r a k m).fst at this
     rw [y4 hr, y4 hr] at this
     have := hv_inj this
     have h10 : (1 : ZMod k) = 0 := by linear_combination -this
     have hv := congrArg ZMod.val h10
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
   let S4 : Finset G.Dart := {d6, (z2 r a k (m - 1)).symm, (z2 r a k m).symm, r (z2 r a k m).symm}
   have hcard4 : S4.card = 4 := by
     have h12' : d6 ≠ (z2 r a k (m - 1)).symm := fun h => by rw [h, hda.2.2.1] at h6sz; omega
     have h13' : d6 ≠ (z2 r a k m).symm := fun h => by rw [h, hda.2.2.2.1] at h6sz; omega
     have h14' : d6 ≠ r (z2 r a k m).symm := fun h => by rw [h, hda.2.2.2.2] at h6sz; omega
     have h24' : (z2 r a k (m - 1)).symm ≠ r (z2 r a k m).symm := fun h => by
       have := hda.2.2.1; rw [h, hda.2.2.2.2] at this; omega
     have h34' : (z2 r a k m).symm ≠ r (z2 r a k m).symm := fun h => by
       have := hda.2.2.2.1; rw [h, hda.2.2.2.2] at this; omega
     simp only [S4]
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34']
     · simp [hne_o, h24']
     · simp [h12', h13', h14']
   have hge4 : 4 ≤ Nat.card (G.neighborSet x) := by
     rw [← k4, ← hcard4]; apply card_le_card
     intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
     simp only [S4, mem_insert, mem_singleton] at hd
     rcases hd with rfl | rfl | rfl | rfl
     · exact h6fst
     · exact hda.1.trans hmx
     · exact hmx
     · exact (g3 r hr _).trans hmx
   omega
 have hFB2_0 : FB2 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro j hj
   have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
   have hdb := m9 hr hmin hf hk hka hk42 j hjB
   have hts := j9 hr hmin hf hk hka hk42 (j - 1) hjB.1
   have hne_mt : (y8 r a k (j - 1)).symm ≠ y7 r a k (j - 1) := by
     intro h; have := congrArg (fun d : G.Dart => d.snd) h
     change (y8 r a k (j - 1)).fst = (y7 r a k (j - 1)).snd at this
     rw [k1 hr, hts.2.2.1] at this
     exact z6 hr hmin hf hk hka hk42 (j - 1) ⟨j - 1, this⟩
   let S4 : Finset G.Dart := {d6, (y8 r a k (j - 1)).symm, y7 r a k (j - 1), r (y7 r a k (j - 1))}
   have hcard4 : S4.card = 4 := by
     have h12' : d6 ≠ (y8 r a k (j - 1)).symm := fun h => by rw [h, hdb.2.2.2.2.2.2.1] at h6sz; omega
     have h13' : d6 ≠ y7 r a k (j - 1) := fun h => by rw [h, hdb.2.2.2.2.2.2.2.1] at h6sz; omega
     have h14' : d6 ≠ r (y7 r a k (j - 1)) := fun h => by rw [h, hdb.2.2.2.2.2.2.2.2] at h6sz; omega
     have h24' : (y8 r a k (j - 1)).symm ≠ r (y7 r a k (j - 1)) := fun h => by
       have := hdb.2.2.2.2.2.2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
     have h34' : y7 r a k (j - 1) ≠ r (y7 r a k (j - 1)) := fun h => by
       have := hdb.2.2.2.2.2.2.2.1; rw [h, hdb.2.2.2.2.2.2.2.2] at this; omega
     simp only [S4]
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34']
     · simp [hne_mt, h24']
     · simp [h12', h13', h14']
   have hge4 : 4 ≤ Nat.card (G.neighborSet x) := by
     rw [← k4, ← hcard4]; apply card_le_card
     intro d hd; rw [mem_filter]; refine ⟨mem_univ d, ?_⟩
     simp only [S4, mem_insert, mem_singleton] at hd
     rcases hd with rfl | rfl | rfl | rfl
     · exact h6fst
     · exact hdb.2.2.2.1.trans hjx
     · exact hdb.2.2.1.trans hjx
     · exact (g3 r hr _).trans (hdb.2.2.1.trans hjx)
   omega
 rw [hFA0_0, hFA1_0, hFA2_0, hFB0_0, hFB2_0]
 simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
 by_cases hFB1_empty : FB1 = ∅
 · rw [hFB1_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
   by_cases hFempty : F = ∅
   · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact le_of_lt (hk x)
   · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
     obtain ⟨j0, hj0S, hj0x⟩ : ∃ j0 : ZMod k, isS r a k j0 ∧ (z2 r a k j0).snd = x := by
       rcases hF_ST i0 hi0 with ⟨hS, hx⟩ | ⟨hT, hx⟩
       · exact ⟨i0, hS, hx⟩
       · exact ⟨i0 + 1, (q2 hr hmin hf hk hka hk42 i0 hT).1, hx⟩
     have hc : (1 / 6 : ℚ) ≤ Kv r x := by
       rw [← hj0x]
       exact a6 hr hmin hf hk hka hk42 j0 hj0S.1 hj0S.2 (by rw [hj0x]; exact hdx3)
     let FS := F.filter (fun i => isS r a k i)
     let FT := F.filter (fun i => isT r a k i)
     have hFS_le : FS.card ≤ 3 := by
       have hcard_x : (univ.filter (fun d : G.Dart => d.fst = x)).card = 3 := by
         rw [k4, hdx3]
       rw [← hcard_x]
       have hinj : Set.InjOn (fun i : ZMod k => (z2 r a k i).symm) (FS : Set (ZMod k)) := by
         intro i1 _ i2 _ heq
         have := congrArg (fun d : G.Dart => d.snd) heq
         change (z2 r a k i1).fst = (z2 r a k i2).fst at this
         rw [y4 hr, y4 hr] at this; exact hv_inj this
       rw [← Finset.card_image_of_injOn hinj]
       apply card_le_card; intro d hd; simp only [Finset.mem_image] at hd
       obtain ⟨i, hi, rfl⟩ := hd
       rcases hF_ST i (mem_filter.mp hi).1 with ⟨_, hix⟩ | ⟨hTi, _⟩
       · exact mem_filter.mpr ⟨mem_univ _, hix⟩
       · exact False.elim (by have := (mem_filter.mp hi).2.1; have := hTi.1; omega)
     have hFT_le : FT.card ≤ 3 := by
       have hcard_x : (univ.filter (fun d : G.Dart => d.fst = x)).card = 3 := by
         rw [k4, hdx3]
       rw [← hcard_x]
       have hinj : Set.InjOn (fun i : ZMod k => (z2 r a k (i + 1)).symm) (FT : Set (ZMod k)) := by
         intro i1 _ i2 _ heq
         have := congrArg (fun d : G.Dart => d.snd) heq
         change (z2 r a k (i1 + 1)).fst = (z2 r a k (i2 + 1)).fst at this
         rw [y4 hr, y4 hr] at this
         have := hv_inj this; linear_combination this
       rw [← Finset.card_image_of_injOn hinj]
       apply card_le_card; intro d hd; simp only [Finset.mem_image] at hd
       obtain ⟨i, hi, rfl⟩ := hd
       rcases hF_ST i (mem_filter.mp hi).1 with ⟨hSi, _⟩ | ⟨_, hix⟩
       · exact False.elim (by have := hSi.1; have := (mem_filter.mp hi).2.1; omega)
       · exact mem_filter.mpr ⟨mem_univ _, hix⟩
     have hFsub : F ⊆ FS ∪ FT := by
       intro i hi; rw [mem_union]
       rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
       · left; exact mem_filter.mpr ⟨hi, hSi⟩
       · right; exact mem_filter.mpr ⟨hi, hTi⟩
     have hcard6 : F.card ≤ 6 := by
       calc F.card ≤ (FS ∪ FT).card := card_le_card hFsub
         _ ≤ FS.card + FT.card := Finset.card_union_le FS FT
         _ ≤ 6 := by omega
     have hcardq : (F.card : ℚ) ≤ 6 := by exact_mod_cast hcard6
     linarith
 · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hFB1_empty
   have ⟨hj0B, hj0x⟩ := (mem_filter.mp hj0).2
   have hdb0 := m9 hr hmin hf hk hka hk42 j0 hj0B
   let e6 := Fp r (r (z2 r a k j0).symm)
   let e5 := (r (z2 r a k j0).symm).symm
   have he5_fst : e5.fst = x := hj0x
   have hre5 : r e5 = e6 := rfl
   have hdx3'' : Nat.card (G.neighborSet e5.fst) = 3 := by rw [he5_fst]; exact hdx3
   obtain ⟨_, _, _, _, hcurv_e⟩ := w3 r hr e5 hdx3''
   rw [hre5, he5_fst, hdb0.1, hdb0.2.1] at hcurv_e
   have hpos_e : (0 : ℚ) < -1 / 2 + 1 / 6 + 1 / 5 + (Fz r (r e6) : ℚ)⁻¹ := by
     have := hk x; norm_num at hcurv_e; linarith
   obtain ⟨hf7, hf_eq7, hf_eq6, hf_le5⟩ := K6 (hf (r e6)) hpos_e
   have ⟨_, _, hfilt_e⟩ := v8 r hr e5
   rw [hdx3''] at hfilt_e
   have hF_0 : F = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro i hi
     obtain ⟨j', hj'S, hj'x⟩ : ∃ j' : ZMod k, isS r a k j' ∧ (z2 r a k j').snd = x := by
       rcases hF_ST i hi with ⟨hS, hx⟩ | ⟨hT, hx⟩
       · exact ⟨i, hS, hx⟩
       · exact ⟨i + 1, (q2 hr hmin hf hk hka hk42 i hT).1, hx⟩
     obtain ⟨d6', d3', h6f', h3f', h6s', h3s', h6c'⟩ := U7 hr hmin hf hk hka hk42 j' hj'S
     have hd3_in : d3' ∈ univ.filter (fun e : G.Dart => e.fst = e5.fst) :=
       mem_filter.mpr ⟨mem_univ d3', (h3f'.trans hj'x).trans he5_fst.symm⟩
     rw [hfilt_e] at hd3_in; simp only [Finset.mem_image, Finset.mem_range] at hd3_in
     obtain ⟨t3, ht3, ht3eq⟩ := hd3_in
     have hre6_3 : Fz r (r e6) = 3 := by
       interval_cases t3
       · exfalso; simp only [iterate_zero, id_eq] at ht3eq; rw [← ht3eq, hdb0.1] at h3s'; omega
       · exfalso; simp only [Function.iterate_one, hre5] at ht3eq; rw [← ht3eq, hdb0.2.1] at h3s'; omega
       · simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq, hre5] at ht3eq
         rwa [ht3eq]
     have hd6_in : d6' ∈ univ.filter (fun e : G.Dart => e.fst = e5.fst) :=
       mem_filter.mpr ⟨mem_univ d6', (h6f'.trans hj'x).trans he5_fst.symm⟩
     rw [hfilt_e] at hd6_in; simp only [Finset.mem_image, Finset.mem_range] at hd6_in
     obtain ⟨t6, ht6, ht6eq⟩ := hd6_in
     have hd6'_eq : d6' = e6 := by
       interval_cases t6
       · exfalso; simp only [iterate_zero, id_eq] at ht6eq; rw [← ht6eq, hdb0.1] at h6s'; omega
       · simp only [Function.iterate_one, hre5] at ht6eq; exact ht6eq.symm
       · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq, hre5] at ht6eq
         rw [← ht6eq, hre6_3] at h6s'; omega
     rcases h6c' with ⟨_, h6o, _⟩ | ⟨_, h6ro, h3o⟩
     · exact l1 hr hmin hf hk hka hk42 j0 j' hj0B.2.2.1 hj'S.1 (hd6'_eq.symm.trans h6o)
     · have h1 : (z2 r a k j').symm = e5 := r.injective (h6ro.symm.trans (hd6'_eq.trans hre5.symm))
       rw [h1] at h3o; rw [h3o, hdb0.1] at h3s'; omega
   rw [hF_0, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
   have h6c : FB1.card ≤ D6.card := l0 hr hmin hf hk hka hk42 x
   have hD6_sub : D6 ⊆ {e5, e6, r e6} := by
     intro d hd
     have hd_in : d ∈ univ.filter (fun e : G.Dart => e.fst = e5.fst) :=
       mem_filter.mpr ⟨mem_univ d, (mem_filter.mp hd).2.1.trans he5_fst.symm⟩
     rw [hfilt_e] at hd_in; simp only [Finset.mem_image, Finset.mem_range] at hd_in
     obtain ⟨t, ht, rfl⟩ := hd_in
     simp only [mem_insert, mem_singleton]
     interval_cases t
     · left; rfl
     · right; left; exact hre5
     · right; right; simp [iterate_succ, hre5]
   by_cases hre6_6 : Fz r (r e6) = 6
   · have hD6_le2 : D6.card ≤ 2 := by
       have hsub2 : D6 ⊆ {e6, r e6} := by
         intro d hd
         have hmem := hD6_sub hd
         simp only [mem_insert, mem_singleton] at hmem ⊢
         rcases hmem with rfl | rfl | rfl
         · exfalso; have := (mem_filter.mp hd).2.2; rw [hdb0.1] at this; omega
         · left; rfl
         · right; rfl
       exact (card_le_card hsub2).trans Finset.card_le_two
     have h1q : (FB1.card : ℚ) ≤ 2 := by exact_mod_cast (h6c.trans hD6_le2)
     have hc := hf_eq6 hre6_6; norm_num at hcurv_e; linarith
   · have hD6_le1 : D6.card ≤ 1 := by
       have hsub1 : D6 ⊆ {e6} := by
         intro d hd
         have hmem := hD6_sub hd
         simp only [mem_insert, mem_singleton] at hmem ⊢
         rcases hmem with rfl | rfl | rfl
         · exfalso; have := (mem_filter.mp hd).2.2; rw [hdb0.1] at this; omega
         · rfl
         · exfalso; exact hre6_6 (mem_filter.mp hd).2.2
       exact (card_le_card hsub1).trans (by simp)
     have h1q : (FB1.card : ℚ) ≤ 1 := by exact_mod_cast (h6c.trans hD6_le1)
     by_cases hre6_7 : Fz r (r e6) = 7
     · have hc := hf_eq7 hre6_7; norm_num at hcurv_e; linarith
     · have hc := hf_le5 (by omega); norm_num at hcurv_e; linarith
private lemma U9 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k]
   (x : Fin n) (hxV : x ∉ Set.range (w1 r a k))
   (hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i)
   (hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i)
   (d6 d5 : G.Dart) (h6fst : d6.fst = x) (h6sz : Fz r d6 = 6)
   (h5fst : d5.fst = x) (h5sz : Fz r d5 = 5)
   (hdx4 : Nat.card (G.neighborSet x) = 4) :
   q9 r a k x ≤ Kv r x := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 let F := univ.filter (fun i : ZMod k => tgt r a k i = x)
 let FA0 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k j = x)
 let FA1 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k (j + 1) = x)
 let FA2 := univ.filter (fun j : ZMod k => U2 r a k j ∧ (z2 r a k j).snd = x)
 let FB0 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)
 let FB1 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)
 let FB2 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)
 let D5 := univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 5)
 let D6 := univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 6)
 change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
   (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
   (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
   (FB2.card : ℚ) * (10 / 1230) ≤ Kv r x
 have hFA0_0 : FA0 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (mem_filter.mp hm).2.2⟩
 have hFA1_0 : FA1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (mem_filter.mp hm).2.2⟩
 rw [hFA0_0, hFA1_0]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
 have hF_ST : ∀ i ∈ F, (isS r a k i ∧ (z2 r a k i).snd = x) ∨
     (isT r a k i ∧ (z2 r a k (i + 1)).snd = x) := by
   intro i hi
   have hti : tgt r a k i = x := (mem_filter.mp hi).2
   rcases Z1 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQ, _⟩ | ⟨hW, _⟩ | ⟨hS, hx⟩ | ⟨hT, hx⟩
   · exact False.elim (hnoQ i hti hQ)
   · exact False.elim (hnoW i hti hW)
   · exact Or.inl ⟨hS, hx.symm.trans hti⟩
   · exact Or.inr ⟨hT, hx.symm.trans hti⟩
 have hdx4' : Nat.card (G.neighborSet d6.fst) = 4 := by rw [h6fst]; exact hdx4
 obtain ⟨hper, _, hcurv⟩ := u1 r hr d6 hdx4'
 rw [h6fst, h6sz] at hcurv
 have ⟨_, _, hfilt⟩ := v8 r hr d6
 rw [hdx4'] at hfilt
 have hd5_in : d5 ∈ univ.filter (fun e : G.Dart => e.fst = d6.fst) :=
   mem_filter.mpr ⟨mem_univ d5, h5fst.trans h6fst.symm⟩
 rw [hfilt] at hd5_in; simp only [Finset.mem_image, Finset.mem_range] at hd5_in
 obtain ⟨t5, ht5, hd5eq⟩ := hd5_in
 have h3356 :
     (Fz r (r d6) = 5 ∧ Fz r (r (r d6)) = 3 ∧ Fz r (r (r (r d6))) = 3) ∨
     (Fz r (r d6) = 3 ∧ Fz r (r (r d6)) = 5 ∧ Fz r (r (r (r d6))) = 3) ∨
     (Fz r (r d6) = 3 ∧ Fz r (r (r d6)) = 3 ∧ Fz r (r (r (r d6))) = 5) := by
   have hpos := hk x
   interval_cases t5
   · exfalso; simp only [iterate_zero, id_eq] at hd5eq; rw [← hd5eq, h6sz] at h5sz; omega
   · left
     have hs1 : Fz r (r d6) = 5 := by simp only [Function.iterate_one] at hd5eq; rwa [hd5eq]
     rw [hs1] at hcurv
     have hp' : (0 : ℚ) < -1 + 1 / 6 + 1 / 5 + (Fz r (r (r d6)) : ℚ)⁻¹ +
         (Fz r (r (r (r d6))) : ℚ)⁻¹ := by norm_num at hcurv; linarith
     obtain ⟨h2, h3⟩ := Z0 (hf _) (hf _) hp'
     exact ⟨hs1, h2, h3⟩
   · right; left
     have hs2 : Fz r (r (r d6)) = 5 := by
       simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hd5eq; rwa [hd5eq]
     rw [hs2] at hcurv
     have hp' : (0 : ℚ) < -1 + 1 / 6 + 1 / 5 + (Fz r (r d6) : ℚ)⁻¹ +
         (Fz r (r (r (r d6))) : ℚ)⁻¹ := by norm_num at hcurv; linarith
     obtain ⟨h1, h3⟩ := Z0 (hf _) (hf _) hp'
     exact ⟨h1, hs2, h3⟩
   · right; right
     have hs3 : Fz r (r (r (r d6))) = 5 := by
       simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hd5eq; rwa [hd5eq]
     rw [hs3] at hcurv
     have hp' : (0 : ℚ) < -1 + 1 / 6 + 1 / 5 + (Fz r (r d6) : ℚ)⁻¹ +
         (Fz r (r (r d6)) : ℚ)⁻¹ := by norm_num at hcurv; linarith
     obtain ⟨h1, h2⟩ := Z0 (hf _) (hf _) hp'
     exact ⟨h1, h2, hs3⟩
 have hkx30 : Kv r x = 1 / 30 := by
   rcases h3356 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> (rw [hcurv, h1, h2, h3]; norm_num)
 have hd6_uniq : ∀ e : G.Dart, e.fst = x → Fz r e = 6 → e = d6 := by
   intro e hef hes
   have hmem : e ∈ univ.filter (fun y : G.Dart => y.fst = d6.fst) :=
     mem_filter.mpr ⟨mem_univ e, hef.trans h6fst.symm⟩
   rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
   obtain ⟨t, ht, rfl⟩ := hmem
   interval_cases t
   · rfl
   · exfalso; simp only [Function.iterate_one] at hes
     rcases h3356 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
   · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hes
     rcases h3356 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
   · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hes
     rcases h3356 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
 have hD6_le1 : D6.card ≤ 1 := by
   have hsub : D6 ⊆ {d6} := fun e he => mem_singleton.mpr
     (hd6_uniq e (mem_filter.mp he).2.1 (mem_filter.mp he).2.2)
   exact (card_le_card hsub).trans (by simp)
 have hD5_le1 : D5.card ≤ 1 := by
   have hcard_le : ∀ d0 : G.Dart, (∀ e ∈ D5, e = d0) → D5.card ≤ 1 := fun d0 hu =>
     (card_le_card (fun e he => mem_singleton.mpr (hu e he))).trans (by simp)
   have hmem_t : ∀ e ∈ D5, ∃ t < 4, r^[t] d6 = e := by
     intro e he
     have hmem : e ∈ univ.filter (fun y : G.Dart => y.fst = d6.fst) :=
       mem_filter.mpr ⟨mem_univ e, (mem_filter.mp he).2.1.trans h6fst.symm⟩
     rw [hfilt] at hmem; simpa only [Finset.mem_image, Finset.mem_range] using hmem
   rcases h3356 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
   · refine hcard_le (r d6) (fun e he => ?_)
     obtain ⟨t, ht, rfl⟩ := hmem_t e he; have hes := (mem_filter.mp he).2.2
     interval_cases t <;> simp only [iterate_zero, iterate_succ, Function.comp_apply, id_eq] at hes ⊢ <;> omega
   · refine hcard_le (r (r d6)) (fun e he => ?_)
     obtain ⟨t, ht, rfl⟩ := hmem_t e he; have hes := (mem_filter.mp he).2.2
     interval_cases t <;> simp only [iterate_zero, iterate_succ, Function.comp_apply, id_eq] at hes ⊢ <;> omega
   · refine hcard_le (r (r (r d6))) (fun e he => ?_)
     obtain ⟨t, ht, rfl⟩ := hmem_t e he; have hes := (mem_filter.mp he).2.2
     interval_cases t <;> simp only [iterate_zero, iterate_succ, Function.comp_apply, id_eq] at hes ⊢ <;> omega
 have hFB1_le1 : FB1.card ≤ 1 := (l0 hr hmin hf hk hka hk42 x).trans hD6_le1
 have hAB_le1 : FA2.card + FB2.card ≤ 1 := (K1 hr hmin hf hk hka hk42 x).trans hD5_le1
 let F1 := F.filter (fun i => isS r a k i ∧ z0 r a k (i - 1) = 6)
 let F2 := F.filter (fun i => isS r a k i ∧ z0 r a k i = 6)
 let F3 := F.filter (fun i => isT r a k i)
 have hF1_eq : ∀ i ∈ F1, (z2 r a k i).symm = d6 ∧ Fz r (r d6) = 3 := by
   intro i hi
   have hiF := (mem_filter.mp hi).1; have ⟨hiS, hprev6⟩ := (mem_filter.mp hi).2
   have hix : (z2 r a k i).snd = x := by
     rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
     · exact h
     · exact False.elim (by have := hiS.1; have := hT.1; omega)
   have hs_o6 : Fz r (z2 r a k i).symm = 6 := by
     rw [w2 hr hmin hf hk hka hk42 i, hprev6]
   have hd6_i : (z2 r a k i).symm = d6 := hd6_uniq _ hix hs_o6
   have hi3 : z0 r a k i = 3 := by
     obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 i hiS.1
     rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
   refine ⟨hd6_i, ?_⟩
   rw [← hd6_i, y3, symm_symm, v2 hka i, hi3]
 have hF2_eq : ∀ i ∈ F2, (z2 r a k i).symm = r (r (r d6)) ∧ Fz r (r (r (r d6))) = 3 := by
   intro i hi
   have hiF := (mem_filter.mp hi).1; have ⟨hiS, hcurr6⟩ := (mem_filter.mp hi).2
   have hix : (z2 r a k i).snd = x := by
     rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
     · exact h
     · exact False.elim (by have := hiS.1; have := hT.1; omega)
   have hs_r6 : Fz r (r (z2 r a k i).symm) = 6 := by
     rw [y3, symm_symm, v2 hka i, hcurr6]
   have hr_d6 : r (z2 r a k i).symm = d6 := hd6_uniq _ ((g3 r hr _).trans hix) hs_r6
   have hd_eq : (z2 r a k i).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
   have hprev3 : z0 r a k (i - 1) = 3 := by
     obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 i hiS.1
     rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
   refine ⟨hd_eq, ?_⟩
   rw [← hd_eq, w2 hr hmin hf hk hka hk42 i, hprev3]
 have hF3_eq : ∀ i ∈ F3, (z2 r a k i).symm = r (r d6) ∧ Fz r (r (r d6)) = 3 := by
   intro i hi
   have hiF := (mem_filter.mp hi).1; have hiT := (mem_filter.mp hi).2
   have hix1 : (z2 r a k (i + 1)).snd = x := by
     rcases hF_ST i hiF with ⟨hS, _⟩ | ⟨_, h⟩
     · exact False.elim (by have := hS.1; have := hiT.1; omega)
     · exact h
   obtain ⟨_, _, hr_eq, hsz1, _, hsz3⟩ := q2 hr hmin hf hk hka hk42 i hiT
   have hr_d6 : r (z2 r a k (i + 1)).symm = d6 := hd6_uniq _ ((g3 r hr _).trans hix1) hsz3
   have hd1 : (z2 r a k (i + 1)).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
   have hd0 : (z2 r a k i).symm = r (r d6) := r.injective (hr_eq.trans hd1)
   exact ⟨hd0, by rw [← hd0, hsz1]⟩
 have hF1_le1 : F1.card ≤ 1 := by
   rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
   have := congrArg (fun d : G.Dart => d.snd) ((hF1_eq i1 hi1).1.trans (hF1_eq i2 hi2).1.symm)
   change (z2 r a k i1).fst = (z2 r a k i2).fst at this
   rw [y4 hr, y4 hr] at this; exact hv_inj this
 have hF2_le1 : F2.card ≤ 1 := by
   rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
   have := congrArg (fun d : G.Dart => d.snd) ((hF2_eq i1 hi1).1.trans (hF2_eq i2 hi2).1.symm)
   change (z2 r a k i1).fst = (z2 r a k i2).fst at this
   rw [y4 hr, y4 hr] at this; exact hv_inj this
 have hF3_le1 : F3.card ≤ 1 := by
   rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
   have := congrArg (fun d : G.Dart => d.snd) ((hF3_eq i1 hi1).1.trans (hF3_eq i2 hi2).1.symm)
   change (z2 r a k i1).fst = (z2 r a k i2).fst at this
   rw [y4 hr, y4 hr] at this; exact hv_inj this
 have hFsub : F ⊆ F1 ∪ F2 ∪ F3 := by
   intro i hi; simp only [mem_union]
   rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
   · rcases hSi.2 with hprev | hcurr
     · left; left; exact mem_filter.mpr ⟨hi, hSi, hprev⟩
     · left; right; exact mem_filter.mpr ⟨hi, hSi, hcurr⟩
   · right; exact mem_filter.mpr ⟨hi, hTi⟩
 rcases h3356 with ⟨h5_1, h3_2, h3_3⟩ | ⟨h3_1, h5_2, h3_3⟩ | ⟨h3_1, h3_2, h5_3⟩
 ·
   have hF1_0 : F1 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro i hi; have := (hF1_eq i hi).2; omega
   have hF_le2 : F.card ≤ 2 := by
     calc F.card ≤ (F1 ∪ F2 ∪ F3).card := card_le_card hFsub
       _ ≤ F1.card + F2.card + F3.card := by
           have := Finset.card_union_le (F1 ∪ F2) F3; have := Finset.card_union_le F1 F2; omega
       _ ≤ 2 := by rw [hF1_0, Finset.card_empty]; omega
   have hd5_mem : d5 ∈ D5 := mem_filter.mpr ⟨mem_univ _, h5fst, h5sz⟩
   have hrd6_mem : r d6 ∈ D5 := mem_filter.mpr ⟨mem_univ _, (g3 r hr _).trans h6fst, h5_1⟩
   have hd5_eq : d5 = r d6 := Finset.card_le_one.mp hD5_le1 _ hd5_mem _ hrd6_mem
   have hFA2_0 : FA2 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro m hm
     have ⟨hmA, hmx⟩ := (mem_filter.mp hm).2
     have hda := V3 hr hmin hf hk hka hk42 m hmA
     have hm5 : r (z2 r a k m).symm ∈ D5 :=
       mem_filter.mpr ⟨mem_univ _, (g3 r hr _).trans hmx, hda.2.2.2.2⟩
     have ho_d6 : (z2 r a k m).symm = d6 :=
       r.injective ((Finset.card_le_one.mp hD5_le1 _ hm5 _ hd5_mem).trans hd5_eq)
     have := hda.2.2.2.1; rw [ho_d6, h6sz] at this; omega
   have hFB2_0 : FB2 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro j hj
     have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
     have hdb := m9 hr hmin hf hk hka hk42 j hjB
     have hj5 : r (y7 r a k (j - 1)) ∈ D5 :=
       mem_filter.mpr ⟨mem_univ _, (g3 r hr _).trans (hdb.2.2.1.trans hjx), hdb.2.2.2.2.2.2.2.2⟩
     have ht_d6 : y7 r a k (j - 1) = d6 :=
       r.injective ((Finset.card_le_one.mp hD5_le1 _ hj5 _ hd5_mem).trans hd5_eq)
     have := hdb.2.2.2.2.2.2.2.1; rw [ht_d6, h6sz] at this; omega
   have hFB1_0 : FB1 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro j hj
     have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
     have hdb := m9 hr hmin hf hk hka hk42 j hjB
     have heq6 : Fp r (r (z2 r a k j).symm) = d6 :=
       hd6_uniq _ ((k0 r hr _).trans hjx) hdb.2.1
     have heq_prev : (r (z2 r a k j).symm).symm = r (r (r d6)) := r.injective (heq6.trans hper.symm)
     have := hdb.1; rw [heq_prev, h3_3] at this; omega
   rw [hFA2_0, hFB1_0, hFB2_0]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
   by_cases hF_le1 : F.card ≤ 1
   · have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
     have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
     rw [hkx30]; linarith
   · have hF3_pos : 0 < F3.card := by
       have := card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
       have := Finset.card_union_le F1 F2; rw [hF1_0, Finset.card_empty] at *; omega
     obtain ⟨i3, hi3⟩ := card_pos.mp hF3_pos
     have hi3F := (mem_filter.mp hi3).1; have hi3T := (mem_filter.mp hi3).2
     have hix1 : (z2 r a k (i3 + 1)).snd = x := by
       rcases hF_ST i3 hi3F with ⟨hS, _⟩ | ⟨_, h⟩
       · exact False.elim (by have := hS.1; have := hi3T.1; omega)
       · exact h
     have hd1_eq : r (z2 r a k (i3 + 1)).symm = d6 := by
       obtain ⟨_, _, _, _, _, hsz3⟩ := q2 hr hmin hf hk hka hk42 i3 hi3T
       exact hd6_uniq _ ((g3 r hr _).trans hix1) hsz3
     have hdefB_j : V5 r a k (i3 + 1) :=
       ⟨by rw [add_sub_cancel_right]; exact hi3T.1, hi3T.2.1, hi3T.2.2,
         by rw [hix1]; exact hdx4, by rw [hd1_eq]; exact h5_1⟩
     have hFB0_ge1 : 1 ≤ FB0.card :=
       card_pos.mpr ⟨i3 + 1, mem_filter.mpr ⟨mem_univ _, hdefB_j, hix1⟩⟩
     have hF2q : (F.card : ℚ) ≤ 2 := by exact_mod_cast hF_le2
     have hB0q : (1 : ℚ) ≤ FB0.card := by exact_mod_cast hFB0_ge1
     rw [hkx30]; linarith
 ·
   have hF3_0 : F3 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro i hi; have := (hF3_eq i hi).2; omega
   have hF_le1 : F.card ≤ 1 := by
     by_contra hgt
     have h1pos : 0 < F1.card := by
       have := card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
       have := Finset.card_union_le F1 F2; rw [hF3_0, Finset.card_empty] at *; omega
     have h2pos : 0 < F2.card := by
       have := card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
       have := Finset.card_union_le F1 F2; rw [hF3_0, Finset.card_empty] at *; omega
     obtain ⟨j1, hj1⟩ := card_pos.mp h1pos; obtain ⟨j2, hj2⟩ := card_pos.mp h2pos
     exact i5 hr hmin hf hk hka hk42 d6 h6sz h5_2 j1 j2
       (mem_filter.mp hj1).2.1.1 (mem_filter.mp hj1).2.2 (hF1_eq j1 hj1).1
       (mem_filter.mp hj2).2.1.1 (mem_filter.mp hj2).2.2 (hF2_eq j2 hj2).1
   have hFB1_0 : FB1 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro j hj
     have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
     have hdb := m9 hr hmin hf hk hka hk42 j hjB
     have heq6 : Fp r (r (z2 r a k j).symm) = d6 :=
       hd6_uniq _ ((k0 r hr _).trans hjx) hdb.2.1
     have heq_prev : (r (z2 r a k j).symm).symm = r (r (r d6)) := r.injective (heq6.trans hper.symm)
     have := hdb.1; rw [heq_prev, h3_3] at this; omega
   rw [hFB1_0, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
   have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
   have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
   have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
   have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
   rw [hkx30]; linarith
 ·
   have hF2_0 : F2 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro i hi; have := (hF2_eq i hi).2; omega
   have hF3_0 : F3 = ∅ := by
     rw [eq_empty_iff_forall_notMem]; intro i hi
     have hiF := (mem_filter.mp hi).1; have hiT := (mem_filter.mp hi).2
     have hix1 : (z2 r a k (i + 1)).snd = x := by
       rcases hF_ST i hiF with ⟨hS, _⟩ | ⟨_, h⟩
       · exact False.elim (by have := hS.1; have := hiT.1; omega)
       · exact h
     obtain ⟨_, _, _, _, hsz2, hsz3⟩ := q2 hr hmin hf hk hka hk42 i hiT
     have hr_d6 : r (z2 r a k (i + 1)).symm = d6 := hd6_uniq _ ((g3 r hr _).trans hix1) hsz3
     have hd1 : (z2 r a k (i + 1)).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
     rw [hd1, h5_3] at hsz2; omega
   have hF_le1 : F.card ≤ 1 := by
     calc F.card ≤ (F1 ∪ F2 ∪ F3).card := card_le_card hFsub
       _ ≤ F1.card + F2.card + F3.card := by
           have := Finset.card_union_le (F1 ∪ F2) F3; have := Finset.card_union_le F1 F2; omega
       _ ≤ 1 := by rw [hF2_0, hF3_0, Finset.card_empty]; omega
   by_cases hFB1_empty : FB1 = ∅
   · rw [hFB1_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
     have hF1q : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF_le1
     have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
     have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
     have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
     rw [hkx30]; linarith
   · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hFB1_empty
     have ⟨hj0B, hj0x⟩ := (mem_filter.mp hj0).2
     have hdb0 := m9 hr hmin hf hk hka hk42 j0 hj0B
     have heq6 : Fp r (r (z2 r a k j0).symm) = d6 :=
       hd6_uniq _ ((k0 r hr _).trans hj0x) hdb0.2.1
     have hF1_0 : F1 = ∅ := by
       rw [eq_empty_iff_forall_notMem]; intro i hi
       exact l1 hr hmin hf hk hka hk42 j0 i hj0B.2.2.1
         (mem_filter.mp hi).2.1.1 (heq6.trans (hF1_eq i hi).1.symm)
     have hF_0 : F = ∅ := by
       rw [eq_empty_iff_forall_notMem]; intro i hi
       have hmem := hFsub hi
       simp only [hF1_0, hF2_0, hF3_0, Finset.empty_union, Finset.notMem_empty] at hmem
     rw [hF_0, Finset.card_empty, Nat.cast_zero, zero_mul]
     have h1q : (FB1.card : ℚ) ≤ 1 := by exact_mod_cast hFB1_le1
     have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
     have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
     have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := mul_nonneg (Nat.cast_nonneg _) (by norm_num)
     rw [hkx30]; linarith
private lemma V9 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k]
   (x : Fin n) (hxV : x ∉ Set.range (w1 r a k))
   (hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i)
   (hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i)
   (d6 : G.Dart) (h6fst : d6.fst = x) (h6sz : Fz r d6 = 6)
   (hno5 : ∀ d : G.Dart, d.fst = x → Fz r d ≠ 5)
   (hdx4 : Nat.card (G.neighborSet x) = 4) :
   q9 r a k x ≤ Kv r x := by
 classical
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 let F := univ.filter (fun i : ZMod k => tgt r a k i = x)
 let FA0 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k j = x)
 let FA1 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k (j + 1) = x)
 let FA2 := univ.filter (fun j : ZMod k => U2 r a k j ∧ (z2 r a k j).snd = x)
 let FB0 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)
 let FB1 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)
 let FB2 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)
 change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
   (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
   (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
   (FB2.card : ℚ) * (10 / 1230) ≤ Kv r x
 have hFA0_0 : FA0 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (mem_filter.mp hm).2.2⟩
 have hFA1_0 : FA1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (mem_filter.mp hm).2.2⟩
 have hD5_0 : (univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 5)) = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro d hd
   exact hno5 d (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
 have h5c : FA2.card + FB2.card ≤
     (univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 5)).card :=
   K1 hr hmin hf hk hka hk42 x
 rw [hD5_0, Finset.card_empty] at h5c
 have hFA2_0 : FA2.card = 0 := by omega
 have hFB2_0 : FB2.card = 0 := by omega
 have hFB1_0 : FB1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro j hj
   have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
   have hdb := m9 hr hmin hf hk hka hk42 j hjB
   exact hno5 (r (z2 r a k j).symm).symm hjx hdb.1
 rw [hFA0_0, hFA1_0, hFA2_0, hFB2_0, hFB1_0, Finset.card_empty]
 simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
 have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := by positivity
 by_cases hFempty : F = ∅
 · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]; linarith [hk x]
 · have hF_ST : ∀ i ∈ F, (isS r a k i ∧ (z2 r a k i).snd = x) ∨
       (isT r a k i ∧ (z2 r a k (i + 1)).snd = x) := by
     intro i hi
     have hti : tgt r a k i = x := (mem_filter.mp hi).2
     rcases Z1 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQ, _⟩ | ⟨hW, _⟩ | ⟨hS, hx⟩ | ⟨hT, hx⟩
     · exact False.elim (hnoQ i hti hQ)
     · exact False.elim (hnoW i hti hW)
     · exact Or.inl ⟨hS, hx.symm.trans hti⟩
     · exact Or.inr ⟨hT, hx.symm.trans hti⟩
   obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
   obtain ⟨j0, hj0S, hj0x⟩ : ∃ j0 : ZMod k, isS r a k j0 ∧ (z2 r a k j0).snd = x := by
     rcases hF_ST i0 hi0 with ⟨hS, hx⟩ | ⟨hT, hx⟩
     · exact ⟨i0, hS, hx⟩
     · exact ⟨i0 + 1, (q2 hr hmin hf hk hka hk42 i0 hT).1, hx⟩
   obtain ⟨_, d3, _, h3fst, _, h3sz, _⟩ := U7 hr hmin hf hk hka hk42 j0 hj0S
   have hdx4' : Nat.card (G.neighborSet d6.fst) = 4 := by rw [h6fst]; exact hdx4
   obtain ⟨hper, _, hcurv⟩ := u1 r hr d6 hdx4'
   rw [h6fst, h6sz] at hcurv
   have ⟨_, _, hfilt⟩ := v8 r hr d6
   rw [hdx4'] at hfilt
   have hd3_in : d3 ∈ univ.filter (fun e : G.Dart => e.fst = d6.fst) :=
     mem_filter.mpr ⟨mem_univ d3, (h3fst.trans hj0x).trans h6fst.symm⟩
   rw [hfilt] at hd3_in; simp only [Finset.mem_image, Finset.mem_range] at hd3_in
   obtain ⟨td3, htd3, hd3eq⟩ := hd3_in
   have hhas3 : Fz r (r d6) = 3 ∨ Fz r (r (r d6)) = 3 ∨
       Fz r (r (r (r d6))) = 3 := by
     interval_cases td3
     · exfalso; simp only [iterate_zero, id_eq] at hd3eq; rw [← hd3eq, h6sz] at h3sz; omega
     · left; simp only [Function.iterate_one] at hd3eq; rwa [hd3eq]
     · right; left; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hd3eq; rwa [hd3eq]
     · right; right; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hd3eq; rwa [hd3eq]
   have hpos4 : (0 : ℚ) < -1 + 1 / 6 + (Fz r (r d6) : ℚ)⁻¹ +
       (Fz r (r (r d6)) : ℚ)⁻¹ + (Fz r (r (r (r d6))) : ℚ)⁻¹ := by
     have := hk x; norm_num at hcurv; linarith
   obtain ⟨hf1_5, hf2_5, hf3_5, _⟩ := e3 (hf _) (hf _) (hf _) hhas3 hpos4
   have hf1_ne5 : Fz r (r d6) ≠ 5 := hno5 _ ((g3 r hr _).trans h6fst)
   have hf2_ne5 : Fz r (r (r d6)) ≠ 5 := hno5 _ ((g3 r hr _).trans ((g3 r hr _).trans h6fst))
   have hf3_ne5 : Fz r (r (r (r d6))) ≠ 5 :=
     hno5 _ ((g3 r hr _).trans ((g3 r hr _).trans ((g3 r hr _).trans h6fst)))
   have hf1_4 : Fz r (r d6) ≤ 4 := by omega
   have hf2_4 : Fz r (r (r d6)) ≤ 4 := by omega
   have hf3_4 : Fz r (r (r (r d6))) ≤ 4 := by omega
   have hd6_uniq : ∀ e : G.Dart, e.fst = x → Fz r e = 6 → e = d6 := by
     intro e hef hes
     have hmem : e ∈ univ.filter (fun y : G.Dart => y.fst = d6.fst) :=
       mem_filter.mpr ⟨mem_univ e, hef.trans h6fst.symm⟩
     rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
     obtain ⟨t, ht, rfl⟩ := hmem
     interval_cases t
     · rfl
     · exfalso; simp only [Function.iterate_one] at hes; omega
     · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hes; omega
     · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hes; omega
   let F1 := F.filter (fun i => isS r a k i ∧ z0 r a k (i - 1) = 6)
   let F2 := F.filter (fun i => isS r a k i ∧ z0 r a k i = 6)
   let F3 := F.filter (fun i => isT r a k i)
   have hF1_eq : ∀ i ∈ F1, (z2 r a k i).symm = d6 ∧ Fz r (r d6) = 3 := by
     intro i hi
     have hiF := (mem_filter.mp hi).1; have ⟨hiS, hprev6⟩ := (mem_filter.mp hi).2
     have hix : (z2 r a k i).snd = x := by
       rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
       · exact h
       · exact False.elim (by have := hiS.1; have := hT.1; omega)
     have hs_o6 : Fz r (z2 r a k i).symm = 6 := by
       rw [w2 hr hmin hf hk hka hk42 i, hprev6]
     have hd6_i : (z2 r a k i).symm = d6 := hd6_uniq _ hix hs_o6
     have hi3 : z0 r a k i = 3 := by
       obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 i hiS.1
       rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
     refine ⟨hd6_i, ?_⟩
     rw [← hd6_i, y3, symm_symm, v2 hka i, hi3]
   have hF2_eq : ∀ i ∈ F2, (z2 r a k i).symm = r (r (r d6)) ∧ Fz r (r (r (r d6))) = 3 := by
     intro i hi
     have hiF := (mem_filter.mp hi).1; have ⟨hiS, hcurr6⟩ := (mem_filter.mp hi).2
     have hix : (z2 r a k i).snd = x := by
       rcases hF_ST i hiF with ⟨_, h⟩ | ⟨hT, _⟩
       · exact h
       · exact False.elim (by have := hiS.1; have := hT.1; omega)
     have hs_r6 : Fz r (r (z2 r a k i).symm) = 6 := by
       rw [y3, symm_symm, v2 hka i, hcurr6]
     have hr_d6 : r (z2 r a k i).symm = d6 := hd6_uniq _ ((g3 r hr _).trans hix) hs_r6
     have hd_eq : (z2 r a k i).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
     have hprev3 : z0 r a k (i - 1) = 3 := by
       obtain ⟨_, _, hcases⟩ := u2 hr hf hk hka hk42 i hiS.1
       rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
     refine ⟨hd_eq, ?_⟩
     rw [← hd_eq, w2 hr hmin hf hk hka hk42 i, hprev3]
   have hF3_eq : ∀ i ∈ F3, (z2 r a k i).symm = r (r d6) ∧ Fz r (r (r d6)) = 3 := by
     intro i hi
     have hiF := (mem_filter.mp hi).1; have hiT := (mem_filter.mp hi).2
     have hix1 : (z2 r a k (i + 1)).snd = x := by
       rcases hF_ST i hiF with ⟨hS, _⟩ | ⟨_, h⟩
       · exact False.elim (by have := hS.1; have := hiT.1; omega)
       · exact h
     obtain ⟨_, _, hr_eq, hsz1, _, hsz3⟩ := q2 hr hmin hf hk hka hk42 i hiT
     have hr_d6 : r (z2 r a k (i + 1)).symm = d6 := hd6_uniq _ ((g3 r hr _).trans hix1) hsz3
     have hd1 : (z2 r a k (i + 1)).symm = r (r (r d6)) := r.injective (hr_d6.trans hper.symm)
     have hd0 : (z2 r a k i).symm = r (r d6) := r.injective (hr_eq.trans hd1)
     exact ⟨hd0, by rw [← hd0, hsz1]⟩
   have hF1_le1 : F1.card ≤ 1 := by
     rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
     have := congrArg (fun d : G.Dart => d.snd) ((hF1_eq i1 hi1).1.trans (hF1_eq i2 hi2).1.symm)
     change (z2 r a k i1).fst = (z2 r a k i2).fst at this
     rw [y4 hr, y4 hr] at this; exact hv_inj this
   have hF2_le1 : F2.card ≤ 1 := by
     rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
     have := congrArg (fun d : G.Dart => d.snd) ((hF2_eq i1 hi1).1.trans (hF2_eq i2 hi2).1.symm)
     change (z2 r a k i1).fst = (z2 r a k i2).fst at this
     rw [y4 hr, y4 hr] at this; exact hv_inj this
   have hF3_le1 : F3.card ≤ 1 := by
     rw [Finset.card_le_one]; intro i1 hi1 i2 hi2
     have := congrArg (fun d : G.Dart => d.snd) ((hF3_eq i1 hi1).1.trans (hF3_eq i2 hi2).1.symm)
     change (z2 r a k i1).fst = (z2 r a k i2).fst at this
     rw [y4 hr, y4 hr] at this; exact hv_inj this
   have hFsub : F ⊆ F1 ∪ F2 ∪ F3 := by
     intro i hi; simp only [mem_union]
     rcases hF_ST i hi with ⟨hSi, _⟩ | ⟨hTi, _⟩
     · rcases hSi.2 with hprev | hcurr
       · left; left; exact mem_filter.mpr ⟨hi, hSi, hprev⟩
       · left; right; exact mem_filter.mpr ⟨hi, hSi, hcurr⟩
     · right; exact mem_filter.mpr ⟨hi, hTi⟩
   have hcard3 : F.card ≤ 3 := by
     calc F.card ≤ (F1 ∪ F2 ∪ F3).card := card_le_card hFsub
       _ ≤ F1.card + F2.card + F3.card := by
           have := Finset.card_union_le (F1 ∪ F2) F3; have := Finset.card_union_le F1 F2; omega
       _ ≤ 3 := by omega
   by_cases hle2 : F.card ≤ 2
   · have hF2q : (F.card : ℚ) ≤ 2 := by exact_mod_cast hle2
     have h1_ge : 3 ≤ Fz r (r d6) := hf _
     have h2_ge : 3 ≤ Fz r (r (r d6)) := hf _
     have h3_ge : 3 ≤ Fz r (r (r (r d6))) := hf _
     set a1 := Fz r (r d6); set a2 := Fz r (r (r d6)); set a3 := Fz r (r (r (r d6)))
     have hkx12 : (1 / 12 : ℚ) ≤ Kv r x := by
       rw [hcurv]
       interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;>
         (norm_num at hpos4 <;> norm_num)
     linarith
   · have heq3 : F.card = 3 := by omega
     have h1pos : 0 < F1.card := by
       have := card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
       have := Finset.card_union_le F1 F2; omega
     have h2pos : 0 < F2.card := by
       have := card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
       have := Finset.card_union_le F1 F2; omega
     have h3pos : 0 < F3.card := by
       have := card_le_card hFsub; have := Finset.card_union_le (F1 ∪ F2) F3
       have := Finset.card_union_le F1 F2; omega
     obtain ⟨i1, hi1⟩ := card_pos.mp h1pos
     obtain ⟨i2, hi2⟩ := card_pos.mp h2pos
     obtain ⟨i3, hi3⟩ := card_pos.mp h3pos
     rw [(hF1_eq i1 hi1).2, (hF3_eq i3 hi3).2, (hF2_eq i2 hi2).2] at hcurv
     rw [heq3, hcurv]; norm_num; linarith
private lemma d7 (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k) [NeZero k]
   (x : Fin n) (hxV : x ∉ Set.range (w1 r a k))
   (hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i)
   (hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i)
   (hno6 : ∀ d : G.Dart, d.fst = x → Fz r d ≠ 6) :
   q9 r a k x ≤ Kv r x := by
 classical
 let F := univ.filter (fun i : ZMod k => tgt r a k i = x)
 let FA0 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k j = x)
 let FA1 := univ.filter (fun j : ZMod k => U2 r a k j ∧ w1 r a k (j + 1) = x)
 let FA2 := univ.filter (fun j : ZMod k => U2 r a k j ∧ (z2 r a k j).snd = x)
 let FB0 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)
 let FB1 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)
 let FB2 := univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)
 let D5 := univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 5)
 change (F.card : ℚ) * (1 / 41) - (FA0.card : ℚ) * (19 / 1230) +
   (FA1.card : ℚ) * (11 / 1230) + (FA2.card : ℚ) * (8 / 1230) -
   (FB0.card : ℚ) * (20 / 1230) + (FB1.card : ℚ) * (10 / 1230) +
   (FB2.card : ℚ) * (10 / 1230) ≤ Kv r x
 have hFA0_0 : FA0 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m, (mem_filter.mp hm).2.2⟩
 have hFA1_0 : FA1 = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro m hm; exact hxV ⟨m + 1, (mem_filter.mp hm).2.2⟩
 have hF_0 : F = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro i hi
   have hti : tgt r a k i = x := (mem_filter.mp hi).2
   obtain ⟨j0, hj0S, hj0x⟩ : ∃ j0 : ZMod k, isS r a k j0 ∧ (z2 r a k j0).snd = x := by
     rcases Z1 hmin hf hk hka hk42 i (hti ▸ hxV) with ⟨hQ, _⟩ | ⟨hW, _⟩ | ⟨hS, hx⟩ | ⟨hT, hx⟩
     · exact False.elim (hnoQ i hti hQ)
     · exact False.elim (hnoW i hti hW)
     · exact ⟨i, hS, hx.symm.trans hti⟩
     · exact ⟨i + 1, (q2 hr hmin hf hk hka hk42 i hT).1, hx.symm.trans hti⟩
   obtain ⟨d6, _, h6f, _, h6s, _, _⟩ := U7 hr hmin hf hk hka hk42 j0 hj0S
   exact hno6 d6 (h6f.trans hj0x) h6s
 have hD6_0 : (univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 6)) = ∅ := by
   rw [eq_empty_iff_forall_notMem]; intro d hd
   exact hno6 d (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
 have h6c : FB1.card ≤
     (univ.filter (fun d : G.Dart => d.fst = x ∧ Fz r d = 6)).card :=
   l0 hr hmin hf hk hka hk42 x
 rw [hD6_0, Finset.card_empty] at h6c
 have hFB1_0 : FB1.card = 0 := by omega
 rw [hFA0_0, hFA1_0, hF_0, Finset.card_empty, hFB1_0]
 simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, add_zero]
 have hB0_nn : (0 : ℚ) ≤ (FB0.card : ℚ) * (20 / 1230) := by positivity
 have h5c : FA2.card + FB2.card ≤ D5.card := K1 hr hmin hf hk hka hk42 x
 by_cases hAB0 : FA2.card + FB2.card = 0
 · have hA0 : FA2.card = 0 := by omega
   have hB20 : FB2.card = 0 := by omega
   rw [hA0, hB20]; simp only [Nat.cast_zero, zero_mul, add_zero]; linarith [hk x]
 · have hex_335 : ∃ d5 : G.Dart, d5.fst = x ∧ Fz r d5 = 5 ∧
       Fz r (r.symm d5) = 3 ∧ Fz r (r.symm (r.symm d5)) = 3 := by
     by_cases hApos : 0 < FA2.card
     · obtain ⟨m, hm⟩ := card_pos.mp hApos
       have ⟨hmA, hmx⟩ := (mem_filter.mp hm).2
       have hda := V3 hr hmin hf hk hka hk42 m hmA
       refine ⟨r (z2 r a k m).symm, (g3 r hr _).trans hmx, hda.2.2.2.2, ?_, ?_⟩
       · rw [symm_apply_apply]; exact hda.2.2.2.1
       · rw [symm_apply_apply]
         have h1 : r.symm (z2 r a k m).symm = (z2 r a k (m - 1)).symm :=
           (Equiv.symm_apply_eq r).mpr hda.2.1.symm
         rw [h1]; exact hda.2.2.1
     · have hBpos : 0 < FB2.card := by omega
       obtain ⟨j, hj⟩ := card_pos.mp hBpos
       have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
       have hdb := m9 hr hmin hf hk hka hk42 j hjB
       refine ⟨r (y7 r a k (j - 1)), (g3 r hr _).trans (hdb.2.2.1.trans hjx),
         hdb.2.2.2.2.2.2.2.2, ?_, ?_⟩
       · rw [symm_apply_apply]; exact hdb.2.2.2.2.2.2.2.1
       · rw [symm_apply_apply]
         have h1 : r.symm (y7 r a k (j - 1)) = (y8 r a k (j - 1)).symm :=
           (Equiv.symm_apply_eq r).mpr hdb.2.2.2.2.2.1.symm
         rw [h1]; exact hdb.2.2.2.2.2.2.1
   obtain ⟨d5, h5fst, h5sz, h3_p1, h3_p2⟩ := hex_335
   have hge3 : 3 ≤ Nat.card (G.neighborSet x) := hmin x
   have hle5 : Nat.card (G.neighborSet x) ≤ 5 := k7 r hf hk x
   have h345 : Nat.card (G.neighborSet x) = 3 ∨
       Nat.card (G.neighborSet x) = 4 ∨ Nat.card (G.neighborSet x) = 5 := by omega
   rcases h345 with hdx3 | hdx4 | hdx5
   · have hdx3' : Nat.card (G.neighborSet d5.fst) = 3 := by rw [h5fst]; exact hdx3
     obtain ⟨hper, _, _, _, hcurv⟩ := w3 r hr d5 hdx3'
     have hr1 : r d5 = r.symm (r.symm d5) := by
       apply r.injective; apply r.injective
       rw [apply_symm_apply, apply_symm_apply]; exact hper
     have hr2 : r (r d5) = r.symm d5 := by
       apply r.injective; rw [apply_symm_apply]; exact hper
     rw [h5fst, h5sz, hr2, hr1, h3_p1, h3_p2] at hcurv
     have ⟨_, _, hfilt⟩ := v8 r hr d5
     rw [hdx3'] at hfilt
     have hD5_le1 : D5.card ≤ 1 := by
       have hsub : D5 ⊆ {d5} := by
         intro e he; rw [mem_singleton]
         have ⟨hef, hes⟩ := (mem_filter.mp he).2
         have hmem : e ∈ univ.filter (fun y : G.Dart => y.fst = d5.fst) :=
           mem_filter.mpr ⟨mem_univ e, hef.trans h5fst.symm⟩
         rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
         obtain ⟨t, ht, rfl⟩ := hmem
         interval_cases t
         · rfl
         · exfalso; simp only [Function.iterate_one, hr1, h3_p2] at hes; omega
         · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq, hr2, h3_p1] at hes; omega
       exact (card_le_card hsub).trans (by simp)
     have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast (h5c.trans hD5_le1)
     have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
     rw [hcurv]; norm_num; linarith
   · have hdx4' : Nat.card (G.neighborSet d5.fst) = 4 := by rw [h5fst]; exact hdx4
     obtain ⟨hper, _, hcurv⟩ := u1 r hr d5 hdx4'
     have hr2 : r (r d5) = r.symm (r.symm d5) := by
       apply r.injective; apply r.injective
       rw [apply_symm_apply, apply_symm_apply]; exact hper
     have hr3 : r (r (r d5)) = r.symm d5 := by
       apply r.injective; rw [apply_symm_apply]; exact hper
     rw [h5fst, h5sz, hr3, hr2, h3_p1, h3_p2] at hcurv
     have hpos4 : (0 : ℚ) < -1 + 1 / 3 + 1 / 3 + 1 / 5 + (Fz r (r d5) : ℚ)⁻¹ := by
       have := hk x; norm_num at hcurv; linarith
     obtain ⟨hf7, hf_eq7, hf_eq5, hf_le4⟩ := W5 (hf (r d5)) hpos4
     have ⟨_, _, hfilt⟩ := v8 r hr d5
     rw [hdx4'] at hfilt
     have hD5_sub : D5 ⊆ {d5, r d5} := by
       intro e he
       have ⟨hef, hes⟩ := (mem_filter.mp he).2
       have hmem : e ∈ univ.filter (fun y : G.Dart => y.fst = d5.fst) :=
         mem_filter.mpr ⟨mem_univ e, hef.trans h5fst.symm⟩
       rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
       obtain ⟨t, ht, rfl⟩ := hmem
       simp only [mem_insert, mem_singleton]
       interval_cases t
       · left; rfl
       · right; rfl
       · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq, hr2, h3_p2] at hes; omega
       · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq, hr3, h3_p1] at hes; omega
     by_cases hf5 : Fz r (r d5) = 5
     · have hD5_le2 : D5.card ≤ 2 := (card_le_card hD5_sub).trans Finset.card_le_two
       have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 2 := by exact_mod_cast (h5c.trans hD5_le2)
       have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
       have hc := hf_eq5 hf5; norm_num at hcurv; linarith
     · have hD5_le1 : D5.card ≤ 1 := by
         have hsub1 : D5 ⊆ {d5} := by
           intro e he
           have hmem := hD5_sub he
           simp only [mem_insert, mem_singleton] at hmem ⊢
           rcases hmem with rfl | rfl
           · rfl
           · exfalso; exact hf5 (mem_filter.mp he).2.2
         exact (card_le_card hsub1).trans (by simp)
       have hAB_le1 : FA2.card + FB2.card ≤ 1 := h5c.trans hD5_le1
       by_cases hf7' : Fz r (r d5) = 7
       · have hFB2_0 : FB2 = ∅ := by
           rw [eq_empty_iff_forall_notMem]; intro j hj
           have ⟨hjB, hjx⟩ := (mem_filter.mp hj).2
           have hdb := m9 hr hmin hf hk hka hk42 j hjB
           have hj5 : r (y7 r a k (j - 1)) ∈ D5 :=
             mem_filter.mpr ⟨mem_univ _, (g3 r hr _).trans (hdb.2.2.1.trans hjx), hdb.2.2.2.2.2.2.2.2⟩
           have heq5 : r (y7 r a k (j - 1)) = d5 :=
             Finset.card_le_one.mp hD5_le1 _ hj5 _ (mem_filter.mpr ⟨mem_univ _, h5fst, h5sz⟩)
           have ht_eq : y7 r a k (j - 1) = r.symm d5 := (Equiv.eq_symm_apply r).mpr heq5
           have hm_eq : (y8 r a k (j - 1)).symm = r.symm (r.symm d5) :=
             r.injective (hdb.2.2.2.2.2.1.trans (ht_eq.trans (apply_symm_apply r _).symm))
           have ho_eq : (z2 r a k (j - 2)).symm = r d5 := by
             apply r.injective; rw [hdb.2.2.2.2.1, hm_eq, ← hr2]
           have hsz_o : Fz r (z2 r a k (j - 2)).symm ≤ 6 := by
             rw [w2 hr hmin hf hk hka hk42 (j - 2)]
             exact m7 hr hmin hf hk hka hk42 _
           rw [ho_eq, hf7'] at hsz_o; omega
         rw [hFB2_0, Finset.card_empty] at hAB_le1 ⊢
         simp only [Nat.cast_zero, zero_mul, add_zero]
         have hAq : (FA2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
         have hc := hf_eq7 hf7'; norm_num at hcurv; linarith
       · have hne6 : Fz r (r d5) ≠ 6 := hno6 _ ((g3 r hr _).trans h5fst)
         have hle4 : Fz r (r d5) ≤ 4 := by omega
         have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast hAB_le1
         have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
         have hc := hf_le4 hle4; norm_num at hcurv; linarith
   · have hdx5' : Nat.card (G.neighborSet d5.fst) = 5 := by rw [h5fst]; exact hdx5
     obtain ⟨_, _, hcurv⟩ := m4 r hr d5 hdx5'
     rw [h5fst, h5sz] at hcurv
     have hpos5 : (0 : ℚ) < -3 / 2 + 1 / 5 + (Fz r (r d5) : ℚ)⁻¹ +
         (Fz r (r (r d5)) : ℚ)⁻¹ + (Fz r (r (r (r d5))) : ℚ)⁻¹ +
         (Fz r (r (r (r (r d5)))) : ℚ)⁻¹ := by
       have := hk x; norm_num at hcurv; linarith
     obtain ⟨hs1, hs2, hs3, hs4⟩ := c8 (hf _) (hf _) (hf _) (hf _) hpos5
     have ⟨_, _, hfilt⟩ := v8 r hr d5
     rw [hdx5'] at hfilt
     have hD5_le1 : D5.card ≤ 1 := by
       have hsub : D5 ⊆ {d5} := by
         intro e he; rw [mem_singleton]
         have ⟨hef, hes⟩ := (mem_filter.mp he).2
         have hmem : e ∈ univ.filter (fun y : G.Dart => y.fst = d5.fst) :=
           mem_filter.mpr ⟨mem_univ e, hef.trans h5fst.symm⟩
         rw [hfilt] at hmem; simp only [Finset.mem_image, Finset.mem_range] at hmem
         obtain ⟨t, ht, rfl⟩ := hmem
         interval_cases t
         · rfl
         · exfalso; simp only [Function.iterate_one] at hes; omega
         · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hes; omega
         · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hes; omega
         · exfalso; simp only [iterate_succ, iterate_zero, Function.comp_apply, id_eq] at hes; omega
       exact (card_le_card hsub).trans (by simp)
     have hABq : (FA2.card : ℚ) + (FB2.card : ℚ) ≤ 1 := by exact_mod_cast (h5c.trans hD5_le1)
     have hFA2_nn : (0 : ℚ) ≤ FA2.card := Nat.cast_nonneg _
     rw [hcurv, hs1, hs2, hs3, hs4]; norm_num; linarith
private lemma V2 (hp : IsPCC G)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (he : n + Nat.card (Quot (Fp r).SameCycle) = Nat.card G.edgeSet + 2)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (hka : Fz r a = k) (hk42 : 42 ≤ k)
   (hnot_quad : ¬ ∀ j : ZMod k, z0 r a k j = 4)
   (hnot_deg4 : ¬ ∀ j : ZMod k, Nat.card (G.neighborSet (w1 r a k j)) = 4) : False := by
 classical
 have : NeZero k := ⟨by omega⟩
 have hmin := hp.2.1
 have hv_inj : Function.Injective (w1 r a k) := j4 hr hmin hf hk hka hk42
 have hcharge : ∀ x : Fin n,
     q9 r a k x ≤
       if x ∈ Set.range (w1 r a k) then Kv r x - (k : ℚ)⁻¹ else Kv r x := by
   intro x
   by_cases hxV : x ∈ Set.range (w1 r a k)
   · rw [if_pos hxV]
     obtain ⟨m, rfl⟩ := hxV
     exact f0 hr hmin hf hk hka hk42 m
   · rw [if_neg hxV]
     by_cases hQ : ∃ i0 : ZMod k, tgt r a k i0 = x ∧ isQ r a k i0
     · obtain ⟨i0, ht0, hQ0⟩ := hQ
       exact f8 hr hmin hf hk hka hk42 hnot_quad x hxV i0 ht0 hQ0
     · by_cases hW : ∃ i0 : ZMod k, tgt r a k i0 = x ∧ isW r a k i0
       · obtain ⟨i0, ht0, hW0⟩ := hW
         exact e8 hr hmin hf hk hka hk42 hnot_deg4 x hxV i0 ht0 hW0
       · have hnoQ : ∀ i : ZMod k, tgt r a k i = x → ¬ isQ r a k i := fun i h1 h2 => hQ ⟨i, h1, h2⟩
         have hnoW : ∀ i : ZMod k, tgt r a k i = x → ¬ isW r a k i := fun i h1 h2 => hW ⟨i, h1, h2⟩
         by_cases hD6 : ∃ d6 : G.Dart, d6.fst = x ∧ Fz r d6 = 6
         · obtain ⟨d6, h6fst, h6sz⟩ := hD6
           have hle4 := Y4 r hf hk x d6 h6fst h6sz
           have hge3 := hmin x
           have h34 : Nat.card (G.neighborSet x) = 3 ∨ Nat.card (G.neighborSet x) = 4 := by omega
           rcases h34 with hdx3 | hdx4
           · exact a5 hr hmin hf hk hka hk42 x hxV hnoQ hnoW d6 h6fst h6sz hdx3
           · by_cases hD5 : ∃ d5 : G.Dart, d5.fst = x ∧ Fz r d5 = 5
             · obtain ⟨d5, h5fst, h5sz⟩ := hD5
               exact U9 hr hmin hf hk hka hk42 x hxV hnoQ hnoW d6 d5 h6fst h6sz h5fst h5sz hdx4
             · exact V9 hr hmin hf hk hka hk42 x hxV hnoQ hnoW d6 h6fst h6sz
                 (fun d h1 h2 => hD5 ⟨d, h1, h2⟩) hdx4
         · exact d7 hr hmin hf hk hka hk42 x hxV hnoQ hnoW (fun d h1 h2 => hD6 ⟨d, h1, h2⟩)
 have hsum_lhs : ∑ x : Fin n, q9 r a k x = (k : ℚ) / 41 := by
   simp only [q9, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul]
   have hcard_tgt : ∑ x : Fin n, (univ.filter (fun i : ZMod k => tgt r a k i = x)).card = k := by
     have h1 := Finset.card_eq_sum_card_fiberwise (f := tgt r a k) (s := (univ : Finset (ZMod k)))
       (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)
     rw [card_univ, ZMod.card] at h1; exact h1.symm
   have hq_tgt : (∑ x : Fin n, ((univ.filter (fun i : ZMod k => tgt r a k i = x)).card : ℚ)) = (k : ℚ) := by
     exact_mod_cast hcard_tgt
   have hq_A0 : (∑ x : Fin n, ((univ.filter (fun m : ZMod k => U2 r a k m ∧ w1 r a k m = x)).card : ℚ)) =
       ((univ.filter (U2 r a k)).card : ℚ) := by exact_mod_cast g5 (U2 r a k) (w1 r a k)
   have hq_A1 : (∑ x : Fin n, ((univ.filter (fun m : ZMod k => U2 r a k m ∧ w1 r a k (m + 1) = x)).card : ℚ)) =
       ((univ.filter (U2 r a k)).card : ℚ) := by exact_mod_cast g5 (U2 r a k) (fun m => w1 r a k (m + 1))
   have hq_A2 : (∑ x : Fin n, ((univ.filter (fun m : ZMod k => U2 r a k m ∧ (z2 r a k m).snd = x)).card : ℚ)) =
       ((univ.filter (U2 r a k)).card : ℚ) := by exact_mod_cast g5 (U2 r a k) (fun m => (z2 r a k m).snd)
   have hq_B0 : (∑ x : Fin n, ((univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k j).snd = x)).card : ℚ)) =
       ((univ.filter (V5 r a k)).card : ℚ) := by exact_mod_cast g5 (V5 r a k) (fun j => (z2 r a k j).snd)
   have hq_B1 : (∑ x : Fin n, ((univ.filter (fun j : ZMod k => V5 r a k j ∧ (r (z2 r a k j).symm).snd = x)).card : ℚ)) =
       ((univ.filter (V5 r a k)).card : ℚ) := by exact_mod_cast g5 (V5 r a k) (fun j => (r (z2 r a k j).symm).snd)
   have hq_B2 : (∑ x : Fin n, ((univ.filter (fun j : ZMod k => V5 r a k j ∧ (z2 r a k (j - 2)).snd = x)).card : ℚ)) =
       ((univ.filter (V5 r a k)).card : ℚ) := by exact_mod_cast g5 (V5 r a k) (fun j => (z2 r a k (j - 2)).snd)
   rw [hq_tgt, hq_A0, hq_A1, hq_A2, hq_B0, hq_B1, hq_B2]
   ring
 have hsum_rhs : ∑ x : Fin n,
     (if x ∈ Set.range (w1 r a k) then Kv r x - (k : ℚ)⁻¹ else Kv r x) = 1 := by
   have hsplit : ∀ x : Fin n,
       (if x ∈ Set.range (w1 r a k) then Kv r x - (k : ℚ)⁻¹ else Kv r x) =
       Kv r x - (if x ∈ Set.range (w1 r a k) then (k : ℚ)⁻¹ else 0) := by
     intro x; split_ifs <;> ring
   simp_rw [hsplit]
   rw [sum_sub_distrib, V7 G r he]
   have hV0_eq : univ.filter (fun x : Fin n => x ∈ Set.range (w1 r a k)) = univ.image (w1 r a k) := by
     ext x; simp
   have hind_sum : ∑ x : Fin n, (if x ∈ Set.range (w1 r a k) then (k : ℚ)⁻¹ else 0) = 1 := by
     rw [← Finset.sum_filter, hV0_eq, sum_const,
       Finset.card_image_of_injective _ hv_inj, card_univ, ZMod.card, nsmul_eq_mul]
     have hkpos : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
     field_simp [hkpos]
   rw [hind_sum]; norm_num
 have hle := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin n))) => hcharge x)
 rw [hsum_lhs, hsum_rhs] at hle
 have hkq : (42 : ℚ) ≤ k := by exact_mod_cast hk42
 linarith
private lemma d9 {n : ℕ} (G : SimpleGraph (Fin n)) (hp : IsPCC G)
   (r : EP G.Dart) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (he : n + Nat.card (Quot (Fp r).SameCycle) = Nat.card G.edgeSet + 2)
   (hf : ∀ d, 3 ≤ Fz r d) (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) : Fz r a ≤ 41 := by
 by_contra hgt
 set k := Fz r a with hka
 have hk42 : 42 ≤ k := by omega
 by_cases hq : ∀ i : ZMod k, z0 r a k i = 4
 · exact f5 hp hr he hf hk hka.symm hk42 hq
 · by_cases hd4 : ∀ i : ZMod k, Nat.card (G.neighborSet (w1 r a k i)) = 4
   · exact i7 hp hr he hf hk hka.symm hk42 hd4
   · exact V2 hp hr he hf hk hka.symm hk42 hq hd4
end MixedBelt
section FaceVector
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private noncomputable def k8 [DecidableRel G.Adj] (r : EP G.Dart) (v : Fin n) : List ℕ :=
 ((univ.filter fun e : G.Dart => e.fst = v).val.map (Fz r)).sort (· ≤ ·)
private def z4 (L : List ℕ) : ℚ :=
 1 - (L.length : ℚ) / 2 + (L.map (fun x : ℕ => (x : ℚ)⁻¹)).sum
private lemma l8 [DecidableRel G.Adj] (r : EP G.Dart) (v : Fin n) :
   (k8 r v : Multiset ℕ) = (univ.filter fun e : G.Dart => e.fst = v).val.map (Fz r) :=
 Multiset.sort_eq _ (· ≤ ·)
private lemma k3 [DecidableRel G.Adj] (r : EP G.Dart) (v : Fin n) :
   (k8 r v).Pairwise (· ≤ ·) :=
 Multiset.pairwise_sort _ (· ≤ ·)
private lemma v6 [DecidableRel G.Adj] (r : EP G.Dart) (v : Fin n) :
   (k8 r v).length = Nat.card (G.neighborSet v) := by
 have h1 : (k8 r v).length = ((k8 r v : Multiset ℕ)).card := (Multiset.coe_card _).symm
 rw [h1, l8, Multiset.card_map]
 exact k4 v
private lemma v4 [DecidableRel G.Adj] (r : EP G.Dart) (v : Fin n) (m : ℕ) :
   m ∈ k8 r v ↔ ∃ d : G.Dart, d.fst = v ∧ Fz r d = m := by
 rw [← Multiset.mem_coe, l8, Multiset.mem_map]
 constructor
 · rintro ⟨d, hd, hdm⟩
   exact ⟨d, (mem_filter.mp hd).2, hdm⟩
 · rintro ⟨d, hdv, hdm⟩
   exact ⟨d, mem_filter.mpr ⟨mem_univ d, hdv⟩, hdm⟩
private lemma i6 [DecidableRel G.Adj] {α : Type*} [AddCommMonoid α]
   (r : EP G.Dart) (v : Fin n) (g : ℕ → α) :
   ((k8 r v).map g).sum = ∑ d ∈ univ.filter (fun e : G.Dart => e.fst = v), g (Fz r d) := by
 rw [← Multiset.sum_coe, ← Multiset.map_coe, l8, Multiset.map_map]
 rfl
private lemma z8 [DecidableRel G.Adj] (r : EP G.Dart) (v : Fin n) :
   Kv r v = z4 (k8 r v) := by
 unfold Kv curvature z4
 rw [v6, i6]
 congr 1; apply sum_congr; · ext d; simp
 · intro _ _; rfl
private lemma Z3 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
   (k8 r d.fst).Perm ((List.range (Nat.card (G.neighborSet d.fst))).map (fun i => Fz r (r^[i] d))) := by
 rw [← Multiset.coe_eq_coe, l8]
 obtain ⟨_, hinj, hfilt⟩ := v8 r hr d
 have hnd : ((List.range (Nat.card (G.neighborSet d.fst))).map (fun i => r^[i] d)).Nodup := by
   rw [List.nodup_map_iff_inj_on List.nodup_range]
   intro i hi j hj heq
   exact hinj i j (List.mem_range.mp hi) (List.mem_range.mp hj) heq
 have hval : (univ.filter fun e : G.Dart => e.fst = d.fst).val =
     ↑((List.range (Nat.card (G.neighborSet d.fst))).map (fun i => r^[i] d)) := by
   rw [hfilt]
   have hnd_s : (Finset.image (fun i => r^[i] d) (Finset.range (Nat.card (G.neighborSet d.fst)))).val.Nodup :=
     Finset.nodup _
   rw [Multiset.ext]
   intro x
   have hiff : x ∈ (Finset.image (fun i => r^[i] d) (Finset.range (Nat.card (G.neighborSet d.fst)))).val ↔
       x ∈ (↑((List.range (Nat.card (G.neighborSet d.fst))).map (fun i => r^[i] d)) : Multiset G.Dart) := by
     simp [eq_comm]
   by_cases hx : x ∈ (Finset.image (fun i => r^[i] d) (Finset.range (Nat.card (G.neighborSet d.fst)))).val
   · rw [Multiset.count_eq_one_of_mem hnd_s hx,
         Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd) (hiff.mp hx)]
   · rw [Multiset.count_eq_zero_of_notMem hx,
         Multiset.count_eq_zero_of_notMem (fun h => hx (hiff.mpr h))]
 rw [hval, Multiset.map_coe, List.map_map]
 rfl
private lemma Z9 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
   (hd : Nat.card (G.neighborSet d.fst) = 3) :
   (k8 r d.fst).Perm [Fz r d, Fz r (r d), Fz r (r.symm d)] := by
 have hp := Z3 r hr d
 rw [hd] at hp
 have hper : r (r (r d)) = d := (w3 r hr d hd).1
 have hr2 : r (r d) = r.symm d := (Equiv.eq_symm_apply r).mpr hper
 simpa [List.range_succ, iterate_succ, iterate_zero, hr2] using hp
private lemma Z8 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
   (hd : Nat.card (G.neighborSet d.fst) = 4) :
   (k8 r d.fst).Perm [Fz r d, Fz r (r d), Fz r (r (r d)), Fz r (r.symm d)] := by
 have hp := Z3 r hr d
 rw [hd] at hp
 have hper : r (r (r (r d))) = d := (u1 r hr d hd).1
 have hr3 : r (r (r d)) = r.symm d := (Equiv.eq_symm_apply r).mpr hper
 simpa [List.range_succ, iterate_succ, iterate_zero, hr3] using hp
private lemma d8 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart)
   (hd : Nat.card (G.neighborSet d.fst) = 5) :
   (k8 r d.fst).Perm
     [Fz r d, Fz r (r d), Fz r (r (r d)), Fz r (r (r (r d))), Fz r (r.symm d)] := by
 have hp := Z3 r hr d
 rw [hd] at hp
 have hper : r (r (r (r (r d)))) = d := (m4 r hr d hd).1
 have hr4 : r (r (r (r d))) = r.symm d := (Equiv.eq_symm_apply r).mpr hper
 simpa [List.range_succ, iterate_succ, iterate_zero, hr4] using hp
private lemma z3 {L1 L2 : List ℕ}
   (h1 : L1.Pairwise (· ≤ ·)) (h2 : L2.Pairwise (· ≤ ·)) (hp : L1.Perm L2) : L1 = L2 :=
 hp.eq_of_pairwise (fun _ _ _ _ hle hge => le_antisymm hle hge) h1 h2
private lemma y9 {L1 L2 : List ℕ} (hp : L1.Perm L2) : z4 L1 = z4 L2 := by
 unfold z4
 rw [hp.length_eq, (hp.map _).sum_eq]
private lemma W1 (r : EP G.Dart) (d : G.Dart) :
   r.symm d = ((Fp r).symm d).symm := by
 rw [Z2, symm_symm]
private lemma j5 (r : EP G.Dart) (e : G.Dart) (h3 : Fz r e.symm = 3) :
   let p := Fp r
   let d := p (p e.symm)
   Fz r d = 3 ∧
   (p d).symm = e ∧
   r.symm d = (r e).symm ∧
   Fz r (r.symm d) = Fz r (r (r e)) ∧
   Fz r (r d) = Fz r (r.symm (r.symm (p e))) := by
 intro p d
 have hfd : Fz r d = 3 := by
   rw [w5, w5, h3]
 have hpd : p d = e.symm := by
   have hper := (u0 r h3).1
   simpa [p, d, iterate_succ, iterate_zero] using hper
 have hpds : (p d).symm = e := by rw [hpd, symm_symm]
 have hpe_symm : p e.symm = r e := by rw [z7, symm_symm]
 have hrd : d = r (r e).symm := by
   change p (p e.symm) = r (r e).symm
   rw [hpe_symm, z7]
 have hrsd : r.symm d = (r e).symm := by rw [hrd, symm_apply_apply]
 have hfs1 : Fz r (r.symm d) = Fz r (r (r e)) := by
   rw [hrsd, ← w5, z7, symm_symm]
 have hpe_eq : p e = r (r d.symm) := by
   rw [z7, ← hpd, z7]
 have hds : d.symm = r.symm (r.symm (p e)) := by
   rw [hpe_eq, symm_apply_apply, symm_apply_apply]
 have hfs2 : Fz r (r d) = Fz r (r.symm (r.symm (p e))) := by
   rw [← hds]
   have h1 := w5 r d.symm
   rw [z7, symm_symm] at h1
   exact h1
 exact ⟨hfd, hpds, hrsd, hfs1, hfs2⟩
end FaceVector
section WeightTheory
private def inL (x : ℕ) : Bool :=
 x == 9 || x == 11 || x == 12 || x == 13 || x == 14 || x == 16 || x == 17 ||
 x == 19 || (20 ≤ x && x ≤ 23) || (31 ≤ x && x ≤ 41)
private def u3 (L : List ℕ) : ℕ :=
 (L.filter inL).foldr max 0
private lemma Z7 {L : List ℕ} (h : ∃ x ∈ L, inL x = true) :
   u3 L ∈ L ∧ inL (u3 L) = true ∧ ∀ x ∈ L, inL x = true → x ≤ u3 L := by
 have haux : ∀ (M : List ℕ), M ≠ [] →
     M.foldr max 0 ∈ M ∧ ∀ y ∈ M, y ≤ M.foldr max 0 := by
   intro M
   induction M with
   | nil => intro h; exact False.elim (h rfl)
   | cons a t ih =>
     intro _
     cases t with
     | nil => simp
     | cons b t' =>
       obtain ⟨hm, hle⟩ := ih (List.cons_ne_nil b t')
       rw [List.foldr_cons]
       constructor
       · rcases max_choice a ((b :: t').foldr max 0) with hmax | hmax
         · rw [hmax]; exact List.mem_cons_self
         · rw [hmax]; exact List.mem_cons_of_mem a hm
       · intro y hy
         rcases mem_cons.mp hy with rfl | hy'
         · exact le_max_left _ _
         · exact (hle y hy').trans (le_max_right _ _)
 obtain ⟨x, hxL, hxin⟩ := h
 have hne : L.filter inL ≠ [] := by
   intro he
   have : x ∈ L.filter inL := List.mem_filter.mpr ⟨hxL, hxin⟩
   rw [he] at this; exact not_mem_nil this
 obtain ⟨hm, hle⟩ := haux (L.filter inL) hne
 have hm' := List.mem_filter.mp hm
 exact ⟨hm'.1, hm'.2, fun y hyL hyin => hle y (List.mem_filter.mpr ⟨hyL, hyin⟩)⟩
private def k2 (L : List ℕ) : Bool :=
 match L with
 | [3, 5, m] => inL m && decide (m ≤ 39)
 | _ => false
private def u5 (L : List ℕ) (f : ℕ) : ℚ :=
 if L = [4, 5, 17] ∨ L = [4, 5, 18] then if f = 5 then 1 else 0
 else if L = [4, 5, 19] then if f = 5 then 3 / 4 else if f = 19 then 1 / 4 else 0
 else if k2 L = true then
   if f = 5 ∨ (inL f = true ∧ f ∈ L) then 1 / 2 else 0
 else if L = [3, 7, 7] ∨ L = [3, 8, 8] ∨ L = [3, 9, 9] ∨ L = [3, 10, 10] ∨
         L = [3, 11, 11] ∨ L = [3, 10, 11] then 0
 else if L = [3, 3, 11] ∨ L = [3, 3, 3, 11] then if f = 11 then 1 / 2 else 0
 else if L.any inL = true then
   let mx := u3 L
   if f = mx then 1 / (L.count mx : ℚ) else 0
 else if L = [3, 3, 3, 5] ∨ L = [3, 3, 3, 3, 5] ∨ L = [3, 3, 5, 6] then 0
 else if 5 ∈ L then
   if f = 5 then 1 / (L.count 5 : ℚ) else 0
 else 0
private def q8 (L : List ℕ) (f : ℕ) : ℚ :=
 if L = [3, 7, 7] ∨ L = [3, 8, 8] ∨ L = [3, 9, 9] ∨ L = [3, 10, 10] ∨
    L = [3, 11, 11] ∨ L = [3, 10, 11] then if f = 3 then 1 else 0
 else if L = [3, 3, 11] ∨ L = [3, 3, 3, 11] then if f = 3 then 1 / 6 else 0
 else if L = [3, 6, 6] ∨ L = [3, 6, 7] then if f = 3 then 1 else 0
 else if L = [3, 3, 6] ∨ L = [3, 3, 4, 6] ∨ L = [3, 3, 5, 6] then if f = 3 then 1 / 2 else 0
 else if L = [3, 3, 3] ∨ L = [3, 3, 3, 3] ∨ L = [3, 3, 3, 4] ∨ L = [3, 3, 3, 5] ∨
    L = [3, 3, 3, 6] ∨ L = [3, 3, 3, 7] ∨ L = [3, 3, 3, 3, 4] ∨ L = [3, 3, 3, 3, 5] then if f = 3 then 1 / 4 else 0
 else if L = [3, 3, 3, 3, 3] then if f = 3 then 1 / 5 else 0
 else 0
private lemma e9 (L : List ℕ) (f : ℕ) : 0 ≤ u5 L f := by
 unfold u5
 split_ifs <;> positivity
private lemma U6 (L : List ℕ) (a : ℕ) (c : ℚ) :
   (L.map (fun x => if x = a then c else (0 : ℚ))).sum = (L.count a : ℚ) * c := by
 induction L with
 | nil => simp
 | cons b t ih =>
   simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
   by_cases h : b = a
   · subst h; simp only [↓reduceIte, beq_self_eq_true, Nat.cast_add, Nat.cast_one]; ring
   · have h' : (b == a) = false := beq_false_of_ne h
     simp only [h, ↓reduceIte, h', Bool.false_eq_true, Nat.add_zero, zero_add]
private lemma a7 (L : List ℕ) :
   (L.map (fun f => u5 L f + q8 L f)).sum ≤ 1 := by
 have hsplit_aux : ∀ (g1 g2 : ℕ → ℚ) (M : List ℕ),
     (M.map (fun f => g1 f + g2 f)).sum = (M.map g1).sum + (M.map g2).sum := by
   intro g1 g2 M
   induction M with
   | nil => simp
   | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
 rw [hsplit_aux]
 by_cases h1 : L = [4, 5, 17] ∨ L = [4, 5, 18]
 · rcases h1 with rfl | rfl <;> norm_num [u5, q8]
 · by_cases h2 : L = [4, 5, 19]
   · subst h2; norm_num [u5, q8]
   · by_cases h3 : k2 L = true
     · have hex35 : ∃ m, inL m = true ∧ L = [3, 5, m] := by
         cases L with
         | nil => simp [k2] at h3
         | cons a t1 =>
           cases t1 with
           | nil => simp [k2] at h3
           | cons b t2 =>
             cases t2 with
             | nil => simp [k2] at h3
             | cons c t3 =>
               cases t3 with
               | cons _ _ => simp [k2] at h3
               | nil =>
                 by_cases ha : a = 3
                 · subst ha
                   by_cases hb : b = 5
                   · subst hb; exact ⟨c, ((Bool.and_eq_true _ _).mp h3).1, rfl⟩
                   · exfalso; simp [k2, hb] at h3
                 · exfalso; simp [k2, ha] at h3
       obtain ⟨m, hm, rfl⟩ := hex35
       have hm3 : m ≠ 3 := by intro he; subst he; simp [inL] at hm
       have hm5 : m ≠ 5 := by intro he; subst he; simp [inL] at hm
       have htri0 : ∀ x, q8 [3, 5, m] x = 0 := by
         intro x; unfold q8
         have hn1 : ¬ ([3, 5, m] = [3, 7, 7] ∨ [3, 5, m] = [3, 8, 8] ∨ [3, 5, m] = [3, 9, 9] ∨
             [3, 5, m] = [3, 10, 10] ∨ [3, 5, m] = [3, 11, 11] ∨ [3, 5, m] = [3, 10, 11]) := by
           rintro (h | h | h | h | h | h) <;> simp at h
         have hn2 : ¬ ([3, 5, m] = [3, 3, 11] ∨ [3, 5, m] = [3, 3, 3, 11]) := by
           rintro (h | h) <;> simp at h
         have hn3 : ¬ ([3, 5, m] = [3, 6, 6] ∨ [3, 5, m] = [3, 6, 7]) := by
           rintro (h | h) <;> simp at h
         have hn4 : ¬ ([3, 5, m] = [3, 3, 6] ∨ [3, 5, m] = [3, 3, 4, 6] ∨ [3, 5, m] = [3, 3, 5, 6]) := by
           rintro (h | h | h) <;> simp at h
         have hn5 : ¬ ([3, 5, m] = [3, 3, 3] ∨ [3, 5, m] = [3, 3, 3, 3] ∨ [3, 5, m] = [3, 3, 3, 4] ∨
             [3, 5, m] = [3, 3, 3, 5] ∨ [3, 5, m] = [3, 3, 3, 6] ∨ [3, 5, m] = [3, 3, 3, 7] ∨
             [3, 5, m] = [3, 3, 3, 3, 4] ∨ [3, 5, m] = [3, 3, 3, 3, 5]) := by
           rintro (h | h | h | h | h | h | h | h) <;> simp at h
         have hn6 : ¬ ([3, 5, m] = [3, 3, 3, 3, 3]) := by intro h; simp at h
         rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6]
       have hdw : ∀ x, u5 [3, 5, m] x = if x = 5 ∨ (inL x = true ∧ x ∈ [3, 5, m]) then 1 / 2 else 0 := by
         intro x; unfold u5
         rw [if_neg h1, if_neg h2, if_pos h3]
       simp only [hdw, htri0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
       have h3in : inL 3 = false := by decide
       have h5in : inL 5 = false := by decide
       simp [h3in, hm, hm5]; norm_num
     · by_cases h4 : L = [3, 7, 7] ∨ L = [3, 8, 8] ∨ L = [3, 9, 9] ∨ L = [3, 10, 10] ∨
           L = [3, 11, 11] ∨ L = [3, 10, 11]
       · rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [u5, q8, k2]
       · by_cases h5 : L = [3, 3, 11] ∨ L = [3, 3, 3, 11]
         · rcases h5 with rfl | rfl <;> norm_num [u5, q8, k2]
         · by_cases h5a : L = [3, 6, 6] ∨ L = [3, 6, 7]
           · rcases h5a with rfl | rfl <;> norm_num [u5, q8, k2, inL]
           · by_cases h5b : L = [3, 3, 6] ∨ L = [3, 3, 4, 6] ∨ L = [3, 3, 5, 6]
             · rcases h5b with rfl | rfl | rfl <;> norm_num [u5, q8, k2, inL]
             · by_cases h5c : L = [3, 3, 3] ∨ L = [3, 3, 3, 3] ∨ L = [3, 3, 3, 4] ∨ L = [3, 3, 3, 5] ∨
                 L = [3, 3, 3, 6] ∨ L = [3, 3, 3, 7] ∨ L = [3, 3, 3, 3, 4] ∨ L = [3, 3, 3, 3, 5]
               · rcases h5c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [u5, q8, k2, inL]
               · by_cases h5d : L = [3, 3, 3, 3, 3]
                 · subst h5d; simp [u5, q8, k2, inL]; norm_num
                 · have htri0 : ∀ x, q8 L x = 0 := by
                     intro x; unfold q8; rw [if_neg h4, if_neg h5, if_neg h5a, if_neg h5b, if_neg h5c, if_neg h5d]
                   have hst0 : (L.map (q8 L)).sum = 0 := by
                     rw [show q8 L = fun _ => 0 from funext htri0]; simp
                   rw [hst0, add_zero]
                   have hn53 : ¬ (L = [3, 3, 3, 5] ∨ L = [3, 3, 3, 3, 5] ∨ L = [3, 3, 5, 6]) := by
                     rintro (h | h | h)
                     · exact h5c (Or.inr (Or.inr (Or.inr (Or.inl h))))
                     · exact h5c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
                     · exact h5b (Or.inr (Or.inr h))
                   by_cases h6 : L.any inL = true
                   · have hdw : u5 L = fun x => if x = u3 L then 1 / (L.count (u3 L) : ℚ) else 0 := by
                       funext x; unfold u5
                       rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
                     rw [hdw, U6]
                     have h6' : ∃ x ∈ L, inL x = true := List.any_eq_true.mp h6
                     have hmem := (Z7 h6').1
                     have hpos : (L.count (u3 L) : ℚ) ≠ 0 := by
                       exact_mod_cast (List.count_pos_iff.mpr hmem).ne'
                     field_simp [hpos]; norm_num
                   · by_cases h7 : 5 ∈ L
                     · have hdw : u5 L = fun x => if x = 5 then 1 / (L.count 5 : ℚ) else 0 := by
                         funext x; unfold u5
                         rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg hn53, if_pos h7]
                       rw [hdw, U6]
                       have hpos : (L.count 5 : ℚ) ≠ 0 := by
                         exact_mod_cast (List.count_pos_iff.mpr h7).ne'
                       field_simp [hpos]; norm_num
                     · have hdw : u5 L = fun _ => 0 := by
                         funext x; unfold u5
                         rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg hn53, if_neg h7]
                       rw [hdw]; simp
private lemma l3 {α : Type*} {L : List α} (h : L.length = 5) :
   ∃ a b c d e, L = [a, b, c, d, e] := by
 rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp_all
private lemma z1 {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
   (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := by
 have haq : (0 : ℚ) < a := by exact_mod_cast ha
 have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
 exact inv_anti₀ haq habq
private lemma m3 {L : List ℕ}
   (hs : L.Pairwise (· ≤ ·))
   (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
   (hge : ∀ x ∈ L, 3 ≤ x) (hle : ∀ x ∈ L, x ≤ 105)
   (hno11 : L ≠ [3, 3, 4, 11])
   (hpos : 0 < z4 L) (hdef : z4 L < 1 / 105) :
   ∃ a b c, L = [a, b, c] ∧
     ((a = 3 ∧ b = 7 ∧ 31 ≤ c ∧ c ≤ 41) ∨
      (a = 3 ∧ b = 8 ∧ 20 ≤ c ∧ c ≤ 23) ∨
      (a = 3 ∧ b = 9 ∧ (c = 16 ∨ c = 17)) ∨
      (a = 3 ∧ b = 10 ∧ c = 14) ∨
      (a = 3 ∧ b = 11 ∧ (c = 12 ∨ c = 13)) ∨
      (a = 4 ∧ b = 5 ∧ (c = 17 ∨ c = 18 ∨ c = 19)) ∨
      (a = 4 ∧ b = 6 ∧ c = 11) ∨
      (a = 4 ∧ b = 7 ∧ c = 9)) := by
 rcases hlen with h3 | h4 | h5
 · rcases List.length_eq_three.mp h3 with ⟨a, b, c, rfl⟩
   simp only [List.pairwise_cons, mem_cons, not_mem_nil, or_false,
     forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
   obtain ⟨⟨hab, hac⟩, hbc⟩ := hs
   have ha3 : 3 ≤ a := hge a (by simp)
   have hc105 : c ≤ 105 := hle c (by simp)
   have hcv : z4 [a, b, c] = -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
     unfold z4; simp; ring
   rw [hcv] at hpos hdef
   have ha_le5 : a ≤ 5 := by
     by_contra h
     have h6 : 6 ≤ a := by omega
     have h1 : (a : ℚ)⁻¹ ≤ 1 / 6 := by simpa using z1 (by omega : 0 < 6) h6
     have h2 : (b : ℚ)⁻¹ ≤ 1 / 6 := by simpa using z1 (by omega : 0 < 6) (h6.trans hab)
     have h3' : (c : ℚ)⁻¹ ≤ 1 / 6 := by simpa using z1 (by omega : 0 < 6) (h6.trans hac)
     linarith
   have hc_inv : (1 / 105 : ℚ) ≤ (c : ℚ)⁻¹ := by
     simpa using z1 (by omega : 0 < c) hc105
   refine ⟨a, b, c, rfl, ?_⟩
   interval_cases a
   ·
     have hb_ge7 : 7 ≤ b := by
       by_contra h
       have h6 : b ≤ 6 := by omega
       have hb1 : (1 / 6 : ℚ) ≤ (b : ℚ)⁻¹ := by simpa using z1 (by omega : 0 < b) h6
       norm_num at hdef; linarith
     have hb_le11 : b ≤ 11 := by
       by_contra h
       have h12 : 12 ≤ b := by omega
       have hb1 : (b : ℚ)⁻¹ ≤ 1 / 12 := by simpa using z1 (by omega : 0 < 12) h12
       have hc1 : (c : ℚ)⁻¹ ≤ 1 / 12 := by simpa using z1 (by omega : 0 < 12) (h12.trans hbc)
       norm_num at hpos; linarith
     interval_cases b
     ·
       have hc_ge31 : 31 ≤ c := by
         by_contra h; have h30 : c ≤ 30 := by omega
         have := z1 (by omega : 0 < c) h30
         norm_num at hdef this; linarith
       have hc_le41 : c ≤ 41 := by
         by_contra h; have h42 : 42 ≤ c := by omega
         have := z1 (by omega : 0 < 42) h42
         norm_num at hpos this; linarith
       left; exact ⟨rfl, rfl, hc_ge31, hc_le41⟩
     ·
       have hc_ge20 : 20 ≤ c := by
         by_contra h; have h19 : c ≤ 19 := by omega
         have := z1 (by omega : 0 < c) h19
         norm_num at hdef this; linarith
       have hc_le23 : c ≤ 23 := by
         by_contra h; have h24 : 24 ≤ c := by omega
         have := z1 (by omega : 0 < 24) h24
         norm_num at hpos this; linarith
       right; left; exact ⟨rfl, rfl, hc_ge20, hc_le23⟩
     ·
       have hc_ge16 : 16 ≤ c := by
         by_contra h; have h15 : c ≤ 15 := by omega
         have := z1 (by omega : 0 < c) h15
         norm_num at hdef this; linarith
       have hc_le17 : c ≤ 17 := by
         by_contra h; have h18 : 18 ≤ c := by omega
         have := z1 (by omega : 0 < 18) h18
         norm_num at hpos this; linarith
       right; right; left; exact ⟨rfl, rfl, by omega⟩
     ·
       have hc_ge14 : 14 ≤ c := by
         by_contra h; have h13 : c ≤ 13 := by omega
         have := z1 (by omega : 0 < c) h13
         norm_num at hdef this; linarith
       have hc_le14 : c ≤ 14 := by
         by_contra h; have h15 : 15 ≤ c := by omega
         have := z1 (by omega : 0 < 15) h15
         norm_num at hpos this; linarith
       right; right; right; left; exact ⟨rfl, rfl, by omega⟩
     ·
       have hc_ge12 : 12 ≤ c := by
         by_contra h; have h11 : c ≤ 11 := by omega
         have := z1 (by omega : 0 < c) h11
         norm_num at hdef this; linarith
       have hc_le13 : c ≤ 13 := by
         by_contra h; have h14 : 14 ≤ c := by omega
         have := z1 (by omega : 0 < 14) h14
         norm_num at hpos this; linarith
       right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
   ·
     have hb_ge5 : 5 ≤ b := by
       by_contra h; have h4 : b = 4 := by omega
       subst h4; norm_num at hdef; linarith
     have hb_le7 : b ≤ 7 := by
       by_contra h; have h8 : 8 ≤ b := by omega
       have hb1 : (b : ℚ)⁻¹ ≤ 1 / 8 := by simpa using z1 (by omega : 0 < 8) h8
       have hc1 : (c : ℚ)⁻¹ ≤ 1 / 8 := by simpa using z1 (by omega : 0 < 8) (h8.trans hbc)
       norm_num at hpos; linarith
     interval_cases b
     ·
       have hc_ge17 : 17 ≤ c := by
         by_contra h; have h16 : c ≤ 16 := by omega
         have := z1 (by omega : 0 < c) h16
         norm_num at hdef this; linarith
       have hc_le19 : c ≤ 19 := by
         by_contra h; have h20 : 20 ≤ c := by omega
         have := z1 (by omega : 0 < 20) h20
         norm_num at hpos this; linarith
       right; right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
     ·
       have hc_ge11 : 11 ≤ c := by
         by_contra h; have h10 : c ≤ 10 := by omega
         have := z1 (by omega : 0 < c) h10
         norm_num at hdef this; linarith
       have hc_le11 : c ≤ 11 := by
         by_contra h; have h12 : 12 ≤ c := by omega
         have := z1 (by omega : 0 < 12) h12
         norm_num at hpos this; linarith
       right; right; right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
     ·
       have hc_ge9 : 9 ≤ c := by
         by_contra h; have h8 : c ≤ 8 := by omega
         have := z1 (by omega : 0 < c) h8
         norm_num at hdef this; linarith
       have hc_le9 : c ≤ 9 := by
         by_contra h; have h10 : 10 ≤ c := by omega
         have := z1 (by omega : 0 < 10) h10
         norm_num at hpos this; linarith
       right; right; right; right; right; right; right; exact ⟨rfl, rfl, by omega⟩
   ·
     exfalso
     have hb_le6 : b ≤ 6 := by
       by_contra h; have h7 : 7 ≤ b := by omega
       have hb1 : (b : ℚ)⁻¹ ≤ 1 / 7 := by simpa using z1 (by omega : 0 < 7) h7
       have hc1 : (c : ℚ)⁻¹ ≤ 1 / 7 := by simpa using z1 (by omega : 0 < 7) (h7.trans hbc)
       norm_num at hpos; linarith
     interval_cases b
     · have hc_le9 : c ≤ 9 := by
         by_contra h; have h10 : 10 ≤ c := by omega
         have := z1 (by omega : 0 < 10) h10
         norm_num at hpos this; linarith
       have := z1 (by omega : 0 < c) hc_le9
       norm_num at hdef this; linarith
     · have hc_le7 : c ≤ 7 := by
         by_contra h; have h8 : 8 ≤ c := by omega
         have := z1 (by omega : 0 < 8) h8
         norm_num at hpos this; linarith
       have := z1 (by omega : 0 < c) hc_le7
       norm_num at hdef this; linarith
 ·
   exfalso
   rcases List.length_eq_four.mp h4 with ⟨a, b, c, d, rfl⟩
   simp only [List.pairwise_cons, mem_cons, not_mem_nil, or_false,
     forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
   obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hs
   have ha3 : 3 ≤ a := hge a (by simp)
   have hd105 : d ≤ 105 := hle d (by simp)
   have hcv : z4 [a, b, c, d] = -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ := by
     unfold z4; simp; ring
   rw [hcv] at hpos hdef
   have ha_eq3 : a = 3 := by
     by_contra h; have h4 : 4 ≤ a := by omega
     have h1 := z1 (by omega : 0 < 4) h4
     have h2 := z1 (by omega : 0 < 4) (h4.trans hab)
     have h3 := z1 (by omega : 0 < 4) (h4.trans hac)
     have h4' := z1 (by omega : 0 < 4) (h4.trans had)
     norm_num at h1 h2 h3 h4'; linarith
   subst ha_eq3
   have hb_le4 : b ≤ 4 := by
     by_contra h; have h5 : 5 ≤ b := by omega
     have h1 := z1 (by omega : 0 < 5) h5
     have h2 := z1 (by omega : 0 < 5) (h5.trans hbc)
     have h3 := z1 (by omega : 0 < 5) (h5.trans hbd)
     norm_num at hpos h1 h2 h3; linarith
   interval_cases b
   ·
     have hc_le5 : c ≤ 5 := by
       by_contra h; have h6 : 6 ≤ c := by omega
       have h1 := z1 (by omega : 0 < 6) h6
       have h2 := z1 (by omega : 0 < 6) (h6.trans hcd)
       norm_num at hpos h1 h2; linarith
     interval_cases c
     · have := z1 (by omega : 0 < d) hd105
       norm_num at hdef this; linarith
     · have hd_le11 : d ≤ 11 := by
         by_contra h; have h12 : 12 ≤ d := by omega
         have := z1 (by omega : 0 < 12) h12
         norm_num at hpos this; linarith
       have hd_ne11 : d ≠ 11 := fun he => hno11 (by rw [he])
       have hd_le10 : d ≤ 10 := by omega
       have := z1 (by omega : 0 < d) hd_le10
       norm_num at hdef this; linarith
     · have hd_le7 : d ≤ 7 := by
         by_contra h; have h8 : 8 ≤ d := by omega
         have := z1 (by omega : 0 < 8) h8
         norm_num at hpos this; linarith
       have := z1 (by omega : 0 < d) hd_le7
       norm_num at hdef this; linarith
   ·
     have hc_eq4 : c = 4 := by
       by_contra h; have h5 : 5 ≤ c := by omega
       have h1 := z1 (by omega : 0 < 5) h5
       have h2 := z1 (by omega : 0 < 5) (h5.trans hcd)
       norm_num at hpos h1 h2; linarith
     subst hc_eq4
     have hd_le5 : d ≤ 5 := by
       by_contra h; have h6 : 6 ≤ d := by omega
       have := z1 (by omega : 0 < 6) h6
       norm_num at hpos this; linarith
     have := z1 (by omega : 0 < d) hd_le5
     norm_num at hdef this; linarith
 ·
   exfalso
   rcases l3 h5 with ⟨a, b, c, d, e, rfl⟩
   simp only [List.pairwise_cons, mem_cons, not_mem_nil, or_false,
     forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
   obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hs
   have ha3 : 3 ≤ a := hge a (by simp)
   have hcv : z4 [a, b, c, d, e] =
       -3 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹ := by
     unfold z4; simp; ring
   rw [hcv] at hpos hdef
   have hd_eq3 : d = 3 := by
     by_contra h; have h4 : 4 ≤ d := by omega
     have h1 := z1 (by omega : 0 < 3) ha3
     have h2 := z1 (by omega : 0 < 3) (ha3.trans hab)
     have h3 := z1 (by omega : 0 < 3) (ha3.trans hac)
     have h4' := z1 (by omega : 0 < 4) h4
     have h5' := z1 (by omega : 0 < 4) (h4.trans hde)
     norm_num at hpos h1 h2 h3 h4' h5'; linarith
   have ha_eq3 : a = 3 := by omega
   have hb_eq3 : b = 3 := by omega
   have hc_eq3 : c = 3 := by omega
   subst ha_eq3; subst hb_eq3; subst hc_eq3; subst hd_eq3
   have he_le5 : e ≤ 5 := by
     by_contra h; have h6 : 6 ≤ e := by omega
     have := z1 (by omega : 0 < 6) h6
     norm_num at hpos this; linarith
   have := z1 (by omega : 0 < e) he_le5
   norm_num at hdef this; linarith
private lemma Y3 {L : List ℕ}
   (hs : L.Pairwise (· ≤ ·))
   (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
   (hge : ∀ x ∈ L, 3 ≤ x) (hle : ∀ x ∈ L, x ≤ 105)
   (hno11 : L ≠ [3, 3, 4, 11])
   (hpos : 0 < z4 L) (hdef : z4 L < 1 / 105) :
   (L.map (fun f => u5 L f + q8 L f)).sum = 1 := by
 obtain ⟨a, b, c, rfl, hcases⟩ := m3 hs hlen hge hle hno11 hpos hdef
 rcases hcases with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
 · interval_cases c <;> norm_num [u5, q8, k2, inL, u3]
 · interval_cases c <;> norm_num [u5, q8, k2, inL, u3]
 · subst hc; norm_num [u5, q8, k2, inL, u3]
 · subst hc; norm_num [u5, q8, k2, inL, u3]
 · norm_num [u5, q8, k2, inL, u3]
 · subst hc; norm_num [u5, q8, k2, inL, u3]
 · subst hc; norm_num [u5, q8, k2, inL, u3]
 · subst hc; norm_num [u5, q8, k2, inL, u3]
 · subst hc; norm_num [u5, q8, k2, inL, u3]
 · subst hc; norm_num [u5, q8, k2, inL, u3]
 · norm_num [u5, q8, k2, inL, u3]
 · norm_num [u5, q8, k2, inL, u3]
end WeightTheory
section FaceCharges
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private noncomputable def y6 (L : List ℕ) (m : ℕ) : ℚ :=
 u5 L m * (z4 L - 1 / 105)
private noncomputable def y5 [DecidableRel G.Adj] (r : EP G.Dart) (d : G.Dart) : ℚ :=
 y6 (k8 r d.fst) (Fz r d)
private noncomputable def m6 [DecidableRel G.Adj] (r : EP G.Dart) (d : G.Dart) : ℚ :=
 q8 (k8 r d.fst) (Fz r d) * (z4 (k8 r d.fst) - 1 / 105)
private noncomputable def w9 [DecidableRel G.Adj] (r : EP G.Dart) (e : G.Dart) : ℚ :=
 if Fz r e.symm = 3 then m6 r ((Fp r) ((Fp r) e.symm)) else 0
private noncomputable def y0 [DecidableRel G.Adj] (r : EP G.Dart) (e : G.Dart) : ℚ :=
 y5 r e + w9 r e
private noncomputable def k9 [DecidableRel G.Adj] (r : EP G.Dart) (a : G.Dart) : ℚ :=
 ∑ d ∈ univ.filter (fun e : G.Dart => (Fp r).SameCycle a e), y0 r d
private lemma W9 (L : List ℕ) {f : ℕ} (hf : f ≠ 3) : q8 L f = 0 := by
 unfold q8
 split_ifs <;> simp_all
private lemma c2 [DecidableRel G.Adj] (r : EP G.Dart) (d : G.Dart) :
   0 ≤ m6 r d := by
 unfold m6 q8
 split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
 · rcases h1 with h | h | h | h | h | h <;> (rw [h]; unfold z4; norm_num)
 · simp
 · rcases h3 with h | h <;> (rw [h]; unfold z4; norm_num)
 · simp
 · rcases h5 with h | h <;> (rw [h]; unfold z4; norm_num)
 · simp
 · rcases h7 with h | h | h <;> (rw [h]; unfold z4; norm_num)
 · simp
 · rcases h9 with h | h | h | h | h | h | h | h <;> (rw [h]; unfold z4; norm_num)
 · simp
 · rw [h11]; unfold z4; norm_num
 · simp
 · simp
private lemma v7 [DecidableRel G.Adj] (r : EP G.Dart) (e : G.Dart) :
   0 ≤ w9 r e := by
 unfold w9
 split_ifs
 · exact c2 r _
 · exact le_rfl
private lemma Z6 [DecidableRel G.Adj] (r : EP G.Dart) :
   ∑ e : G.Dart, w9 r e = ∑ d : G.Dart, m6 r d := by
 classical
 have hlhs : ∑ e : G.Dart, w9 r e =
     ∑ e ∈ univ.filter (fun e : G.Dart => Fz r e.symm = 3),
       m6 r ((Fp r) ((Fp r) e.symm)) := by
   unfold w9
   rw [← Finset.sum_filter]
 have hrhs : ∑ d : G.Dart, m6 r d =
     ∑ d ∈ univ.filter (fun d : G.Dart => Fz r d = 3), m6 r d := by
   rw [Finset.sum_filter]
   apply sum_congr rfl
   intro d _
   by_cases h3 : Fz r d = 3
   · rw [if_pos h3]
   · rw [if_neg h3]; unfold m6; rw [W9 _ h3, zero_mul]
 rw [hlhs, hrhs]
 apply sum_bij (fun e _ => (Fp r) ((Fp r) e.symm))
 · intro e he
   have h3 : Fz r e.symm = 3 := (mem_filter.mp he).2
   exact mem_filter.mpr ⟨mem_univ _, (j5 r e h3).1⟩
 · intro e1 he1 e2 he2 heq
   have h31 := (mem_filter.mp he1).2
   have h32 := (mem_filter.mp he2).2
   have h1 := (j5 r e1 h31).2.1
   have h2 := (j5 r e2 h32).2.1
   rw [← h1, ← h2, heq]
 · intro d hd
   have h3 : Fz r d = 3 := (mem_filter.mp hd).2
   refine ⟨((Fp r) d).symm, ?_, ?_⟩
   · apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
     rw [symm_symm, w5, h3]
   · rw [symm_symm]
     have hper := (u0 r h3).1
     simpa [iterate_succ, iterate_zero] using hper
 · intro _ _; rfl
private lemma a9 [DecidableRel G.Adj] (r : EP G.Dart)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (he : n + Nat.card (Quot (Fp r).SameCycle) = Nat.card G.edgeSet + 2)
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11]) :
   ∑ e : G.Dart, y0 r e ≤ 2 - (n : ℚ) / 105 := by
 classical
 have h1 : ∑ e : G.Dart, y0 r e =
     ∑ d : G.Dart, (u5 (k8 r d.fst) (Fz r d) + q8 (k8 r d.fst) (Fz r d)) *
       (z4 (k8 r d.fst) - 1 / 105) := by
   simp only [y0, sum_add_distrib, Z6]
   rw [← sum_add_distrib]
   apply sum_congr rfl
   intro d _
   unfold y5 y6 m6
   ring
 rw [h1, ← sum_fiberwise univ (fun d : G.Dart => d.fst)]
 have hv_le : ∀ v : Fin n,
     (∑ d ∈ univ.filter (fun d : G.Dart => d.fst = v),
       (u5 (k8 r d.fst) (Fz r d) + q8 (k8 r d.fst) (Fz r d)) *
         (z4 (k8 r d.fst) - 1 / 105)) ≤ Kv r v - 1 / 105 := by
   intro v
   have hpull : (∑ d ∈ univ.filter (fun d : G.Dart => d.fst = v),
       (u5 (k8 r d.fst) (Fz r d) + q8 (k8 r d.fst) (Fz r d)) *
         (z4 (k8 r d.fst) - 1 / 105)) =
       ((k8 r v).map (fun f => u5 (k8 r v) f + q8 (k8 r v) f)).sum *
         (Kv r v - 1 / 105) := by
     rw [z8, i6, Finset.sum_mul]
     apply sum_congr rfl
     intro d hd
     rw [(mem_filter.mp hd).2]
   rw [hpull]
   by_cases hdef : Kv r v < 1 / 105
   · have hlen : (k8 r v).length = 3 ∨ (k8 r v).length = 4 ∨ (k8 r v).length = 5 := by
       rw [v6]
       have := hmin v; have := k7 r hf hk v; omega
     have hge : ∀ x ∈ k8 r v, 3 ≤ x := fun x hx => by
       obtain ⟨d, _, rfl⟩ := (v4 r v x).mp hx; exact hf d
     have hle : ∀ x ∈ k8 r v, x ≤ 105 := fun x hx => by
       obtain ⟨d, _, rfl⟩ := (v4 r v x).mp hx; exact hmax d
     have hpos : 0 < z4 (k8 r v) := by rw [← z8]; exact hk v
     have hdef' : z4 (k8 r v) < 1 / 105 := by rw [← z8]; exact hdef
     rw [Y3 (k3 r v) hlen hge hle (hno11 v) hpos hdef', one_mul]
   · have hnn : 0 ≤ Kv r v - 1 / 105 := by linarith
     have hle1 := a7 (k8 r v)
     nlinarith
 have hsum_le := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin n))) => hv_le v)
 have hrhs : ∑ v : Fin n, (Kv r v - 1 / 105) = 2 - (n : ℚ) / 105 := by
   rw [sum_sub_distrib, V7 G r he, sum_const, card_univ,
     Fintype.card_fin, nsmul_eq_mul]
   ring
 linarith
private lemma u9 [DecidableRel G.Adj] (r : EP G.Dart)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk0 : 0 < k) [NeZero k] :
   k9 r a = ∑ i : ZMod k, y0 r (z5 r a k i) := by
 classical
 unfold k9
 symm
 apply sum_bij (fun i _ => z5 r a k i)
 · intro i _
   exact mem_filter.mpr ⟨mem_univ _, Z5 i⟩
 · intro i _ j _ heq
   exact U8 hka hk0 heq
 · intro d hd
   have hsc : (Fp r).SameCycle a d := (mem_filter.mp hd).2
   have hcard : (univ.filter (fun y => (Fp r).SameCycle a y)).card = k := by
     rw [← g0]; exact hka
   obtain ⟨_, _, _, hiff⟩ := j3 (Fp r) a
   rw [hcard] at hiff
   obtain ⟨t, ht, rfl⟩ := (hiff d).mp hsc
   refine ⟨(t : ZMod k), mem_univ _, ?_⟩
   unfold z5
   rw [val_natCast, Nat.mod_eq_of_lt ht]
 · intro _ _; rfl
private lemma m8 {k : ℕ} [NeZero k] (f : ZMod k → ℚ) (P : ZMod k → ℚ) :
   ∑ i : ZMod k, f i = ∑ i : ZMod k, (f i + P i - P (i + 1)) := by
 have h : ∑ i : ZMod k, P (i + 1) = ∑ i : ZMod k, P i :=
   Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) P
 simp only [sum_sub_distrib, sum_add_distrib, h, add_sub_cancel_right]
private lemma m5 {k : ℕ} [NeZero k] (hodd : k % 2 = 1) (f : ZMod k → Bool) :
   ∃ i : ZMod k, f i = f (i + 1) := by
 by_contra h
 push Not at h
 have hstep : ∀ t : ℕ, f (t : ZMod k) = (if t % 2 = 0 then f 0 else !f 0) := by
   intro t
   induction t with
   | zero => simp
   | succ t ih =>
     have hne := h (t : ZMod k)
     push_cast
     rw [ih] at hne
     have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
     rcases ht with h0 | h1
     · rw [if_pos h0] at hne
       rw [if_neg (by omega : (t + 1) % 2 ≠ 0)]
       cases hf0 : f 0 <;> cases hf1 : f ((t : ZMod k) + 1) <;> simp_all
     · rw [if_neg (by omega : t % 2 ≠ 0)] at hne
       rw [if_pos (by omega : (t + 1) % 2 = 0)]
       cases hf0 : f 0 <;> cases hf1 : f ((t : ZMod k) + 1) <;> simp_all
 have hk := hstep k
 rw [ZMod.natCast_self, if_neg (by omega : k % 2 ≠ 0)] at hk
 cases hf0 : f 0 <;> simp [hf0] at hk
private lemma g7 {k : ℕ} [NeZero k] (P : ZMod k → Bool)
   (ht : ∃ i, P i = true) (hf : ∃ j, P j = false) :
   (∃ i, P i = true ∧ P (i + 1) = false) ∧ (∃ j, P j = false ∧ P (j + 1) = true) := by
 constructor
 · by_contra hall
   push Not at hall
   obtain ⟨i0, hi0⟩ := ht
   have hind : ∀ t : ℕ, P (i0 + (t : ZMod k)) = true := by
     intro t; induction t with
     | zero => simpa using hi0
     | succ t ih =>
       have h1 := hall (i0 + (t : ZMod k)) ih
       have h2 : i0 + ((t + 1 : ℕ) : ZMod k) = i0 + (t : ZMod k) + 1 := by push_cast; ring
       rw [h2]; cases hp : P (i0 + (t : ZMod k) + 1) <;> simp_all
   obtain ⟨j0, hj0⟩ := hf
   have h3 := hind (j0 - i0).val
   rw [natCast_zmod_val, add_sub_cancel] at h3
   rw [h3] at hj0; exact Bool.noConfusion hj0
 · by_contra hall
   push Not at hall
   obtain ⟨j0, hj0⟩ := hf
   have hind : ∀ t : ℕ, P (j0 + (t : ZMod k)) = false := by
     intro t; induction t with
     | zero => simpa using hj0
     | succ t ih =>
       have h1 := hall (j0 + (t : ZMod k)) ih
       have h2 : j0 + ((t + 1 : ℕ) : ZMod k) = j0 + (t : ZMod k) + 1 := by push_cast; ring
       rw [h2]; cases hp : P (j0 + (t : ZMod k) + 1) <;> simp_all
   obtain ⟨i0, hi0⟩ := ht
   have h3 := hind (i0 - j0).val
   rw [natCast_zmod_val, add_sub_cancel] at h3
   rw [h3] at hi0; exact Bool.noConfusion hi0
private lemma v9 [DecidableRel G.Adj] (r : EP G.Dart)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk0 : 0 < k) [NeZero k] (i : ZMod k) :
   Fz r (z5 r a k i) = k ∧
   Fz r (r (z5 r a k i)) = z0 r a k i ∧
   Fz r (r.symm (z5 r a k i)) = z0 r a k (i - 1) := by
 refine ⟨w0 hka i, ?_, ?_⟩
 · unfold z0
   have h1 := w5 r (z5 r a k i).symm
   rw [z7, symm_symm] at h1
   exact h1
 · unfold z0
   rw [W1]
   have hp : (Fp r).symm (z5 r a k i) = z5 r a k (i - 1) := by
     have h1 := m0 hka hk0 (i - 1)
     rw [sub_add_cancel] at h1
     rw [← h1, symm_apply_apply]
   rw [hp]
private lemma u6 [DecidableRel G.Adj] (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (a : G.Dart) (k : ℕ) [NeZero k] (i : ZMod k) :
   0 < z0 r a k i := by
 have := hf (z5 r a k i).symm; unfold z0; omega
private lemma q3 [DecidableRel G.Adj] (r : EP G.Dart)
   (hf : ∀ d, 3 ≤ Fz r d) (a : G.Dart) (k : ℕ) [NeZero k] (i : ZMod k) :
   3 ≤ z0 r a k i := hf (z5 r a k i).symm
private lemma v5 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (d : G.Dart) :
   let m := Fz r d
   let s1 := Fz r (r.symm d)
   let s2 := Fz r (r d)
   (Nat.card (G.neighborSet d.fst) = 3 ∧ (k8 r d.fst).Perm [m, s2, s1]) ∨
   (Nat.card (G.neighborSet d.fst) = 4 ∧
     (k8 r d.fst).Perm [m, s2, Fz r (r (r d)), s1]) ∨
   (Nat.card (G.neighborSet d.fst) = 5 ∧
     (k8 r d.fst).Perm [m, s2, Fz r (r (r d)), Fz r (r (r (r d))), s1]) := by
 have hge := hmin d.fst
 have hle := k7 r hf hk d.fst
 have h345 : Nat.card (G.neighborSet d.fst) = 3 ∨ Nat.card (G.neighborSet d.fst) = 4 ∨
     Nat.card (G.neighborSet d.fst) = 5 := by omega
 rcases h345 with h3 | h4 | h5
 · left; exact ⟨h3, Z9 r hr d h3⟩
 · right; left; exact ⟨h4, Z8 r hr d h4⟩
 · right; right; exact ⟨h5, d8 r hr d h5⟩
private lemma u4 {a b c : ℕ} :
   ([a, b, c] : List ℕ).Perm [c, b, a] ∧ ([a, b, c] : List ℕ).Perm [b, c, a] ∧
   ([a, b, c] : List ℕ).Perm [c, a, b] ∧ ([a, b, c] : List ℕ).Perm [a, c, b] ∧
   ([a, b, c] : List ℕ).Perm [b, a, c] := by
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · exact (List.Perm.swap b a [c]).trans ((List.Perm.cons b (List.Perm.swap c a [])).trans (List.Perm.swap c b [a]))
 · exact (List.Perm.swap b a [c]).trans (List.Perm.cons b (List.Perm.swap c a []))
 · exact (List.Perm.cons a (List.Perm.swap c b [])).trans (List.Perm.swap c a [b])
 · exact List.Perm.cons a (List.Perm.swap c b [])
 · exact List.Perm.swap b a [c]
private lemma b0 {L : List ℕ}
   (hs : L.Pairwise (· ≤ ·))
   (hge : ∀ x ∈ L, 3 ≤ x) (hpos : 0 < z4 L)
   {b : ℕ} (hb : 7 ≤ b)
   (hperm : L.Perm [3, b, b] ∨ (∃ x, L.Perm [3, b, x, b]) ∨ (∃ x y, L.Perm [3, b, x, y, b])) :
   L = [3, b, b] := by
 rcases hperm with hp | ⟨x, hp⟩ | ⟨x, y, hp⟩
 · exact z3 hs (by simp [show (3 : ℕ) ≤ b by omega]) hp
 · exfalso
   rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
   have hx3 : 3 ≤ x := hge x (hp.mem_iff.mpr (by simp))
   have h1 := z1 (by omega : 0 < 7) hb
   have h2 := z1 (by omega : 0 < 3) hx3
   norm_num at h1 h2; linarith
 · exfalso
   rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
   have hx3 : 3 ≤ x := hge x (hp.mem_iff.mpr (by simp))
   have hy3 : 3 ≤ y := hge y (hp.mem_iff.mpr (by simp))
   have h1 := z1 (by omega : 0 < 7) hb
   have h2 := z1 (by omega : 0 < 3) hx3
   have h3 := z1 (by omega : 0 < 3) hy3
   norm_num at h1 h2 h3; linarith
private lemma g9 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk12 : 12 ≤ k) [NeZero k]
   (i : ZMod k) (b : ℕ) (hb : b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11)
   (hprev : z0 r a k (i - 1) = b) (hcurr : z0 r a k i = 3)
   (hnext : z0 r a k (i + 1) = b) :
   w9 r (z5 r a k i) = z4 [3, b, b] - 1 / 105 := by
 have hk0 : 0 < k := by omega
 have hb7 : 7 ≤ b := by omega
 have hge_v : ∀ v, ∀ x ∈ k8 r v, 3 ≤ x := fun v x hx => by
   obtain ⟨d, _, rfl⟩ := (v4 r v x).mp hx; exact hf d
 have hpos_v : ∀ v, 0 < z4 (k8 r v) := fun v => by
   rw [← z8]; exact hk v
 have hi_sides := v9 r a k hka hk0 i
 have hi1_sides := v9 r a k hka hk0 (i + 1)
 have hdeg_i : Nat.card (G.neighborSet (z5 r a k i).fst) = 3 := by
   rcases v5 r hr hmin hf hmax hk (z5 r a k i) with ⟨h3, _⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
   · exact h3
   · exfalso
     rw [hi_sides.1, hi_sides.2.1, hi_sides.2.2, hprev, hcurr] at hp
     have hv := hpos_v (z5 r a k i).fst
     rw [y9 hp] at hv; unfold z4 at hv; simp at hv
     have h1 := z1 (by omega : 0 < 12) hk12
     have h2 := z1 (by omega : 0 < 7) hb7
     have h3 := z1 (by omega : 0 < 3) (hf (r (r (z5 r a k i))))
     norm_num at h1 h2 h3; linarith
   · exfalso
     rw [hi_sides.1, hi_sides.2.1, hi_sides.2.2, hprev, hcurr] at hp
     have hv := hpos_v (z5 r a k i).fst
     rw [y9 hp] at hv; unfold z4 at hv; simp at hv
     have h1 := z1 (by omega : 0 < 12) hk12
     have h2 := z1 (by omega : 0 < 7) hb7
     have h3 := z1 (by omega : 0 < 3) (hf (r (r (z5 r a k i))))
     have h4 := z1 (by omega : 0 < 3) (hf (r (r (r (z5 r a k i)))))
     norm_num at h1 h2 h3 h4; linarith
 have hdeg_i1 : Nat.card (G.neighborSet (z5 r a k (i + 1)).fst) = 3 := by
   rcases v5 r hr hmin hf hmax hk (z5 r a k (i + 1)) with ⟨h3, _⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
   · exact h3
   · exfalso
     rw [hi1_sides.1, hi1_sides.2.1, hi1_sides.2.2, add_sub_cancel_right, hcurr, hnext] at hp
     have hv := hpos_v (z5 r a k (i + 1)).fst
     rw [y9 hp] at hv; unfold z4 at hv; simp at hv
     have h1 := z1 (by omega : 0 < 12) hk12
     have h2 := z1 (by omega : 0 < 7) hb7
     have h3 := z1 (by omega : 0 < 3) (hf (r (r (z5 r a k (i + 1)))))
     norm_num at h1 h2 h3; linarith
   · exfalso
     rw [hi1_sides.1, hi1_sides.2.1, hi1_sides.2.2, add_sub_cancel_right, hcurr, hnext] at hp
     have hv := hpos_v (z5 r a k (i + 1)).fst
     rw [y9 hp] at hv; unfold z4 at hv; simp at hv
     have h1 := z1 (by omega : 0 < 12) hk12
     have h2 := z1 (by omega : 0 < 7) hb7
     have h3 := z1 (by omega : 0 < 3) (hf (r (r (z5 r a k (i + 1)))))
     have h4 := z1 (by omega : 0 < 3) (hf (r (r (r (z5 r a k (i + 1))))))
     norm_num at h1 h2 h3 h4; linarith
 have h3e : Fz r (z5 r a k i).symm = 3 := hcurr
 have hap := j5 r (z5 r a k i) h3e
 set d := (Fp r) ((Fp r) (z5 r a k i).symm)
 have hper_i : r (r (r (z5 r a k i))) = z5 r a k i := (w3 r hr _ hdeg_i).1
 have hr2_i : r (r (z5 r a k i)) = r.symm (z5 r a k i) := (Equiv.eq_symm_apply r).mpr hper_i
 have hper_i1 : r (r (r (z5 r a k (i + 1)))) = z5 r a k (i + 1) := (w3 r hr _ hdeg_i1).1
 have hrs2_i1 : r.symm (r.symm (z5 r a k (i + 1))) = r (z5 r a k (i + 1)) := by
   apply r.injective; apply r.injective
   rw [apply_symm_apply, apply_symm_apply]; exact hper_i1.symm
 have hfs_l : Fz r (r.symm d) = b := by
   rw [hap.2.2.2.1, hr2_i, hi_sides.2.2, hprev]
 have hfs_r : Fz r (r d) = b := by
   rw [hap.2.2.2.2, m0 hka hk0 i, hrs2_i1, hi1_sides.2.1, hnext]
 have hfvec_d : k8 r d.fst = [3, b, b] := by
   apply b0 (k3 r d.fst) (hge_v d.fst) (hpos_v d.fst) hb7
   rcases v5 r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
   · left; rw [hap.1, hfs_r, hfs_l] at hp; exact hp
   · right; left; rw [hap.1, hfs_r, hfs_l] at hp; exact ⟨_, hp⟩
   · right; right; rw [hap.1, hfs_r, hfs_l] at hp; exact ⟨_, _, hp⟩
 unfold w9 m6
 rw [if_pos h3e]
 change q8 (k8 r d.fst) (Fz r d) * (z4 (k8 r d.fst) - 1 / 105) = _
 rw [hfvec_d, hap.1]
 rcases hb with rfl | rfl | rfl | rfl | rfl <;> norm_num [q8]
private lemma j7 {L : List ℕ}
   (hge : 1 / 105 ≤ z4 L) (m : ℕ) : 0 ≤ y6 L m :=
 mul_nonneg (e9 L m) (by linarith)
private lemma Y6 {L : List ℕ} {m : ℕ}
   (hs : L.Pairwise (· ≤ ·))
   (hm_in : inL m = true) (hm_mem : m ∈ L)
   (hm_max : ∀ x ∈ L, inL x = true → x ≤ m)
   (hm_uniq : L.count m = 1)
   (hne1 : L ≠ [4, 5, 17] ∧ L ≠ [4, 5, 18] ∧ L ≠ [4, 5, 19])
   (hne35 : k2 L = false)
   (hne4 : L ≠ [3, 7, 7] ∧ L ≠ [3, 8, 8] ∧ L ≠ [3, 9, 9] ∧ L ≠ [3, 10, 10] ∧
           L ≠ [3, 11, 11] ∧ L ≠ [3, 10, 11])
   (hne5 : L ≠ [3, 3, 11] ∧ L ≠ [3, 3, 3, 11]) :
   u5 L m = 1 := by
 have h1 : ¬ (L = [4, 5, 17] ∨ L = [4, 5, 18]) := by rintro (h | h); exact hne1.1 h; exact hne1.2.1 h
 have h2 : L ≠ [4, 5, 19] := hne1.2.2
 have h3 : k2 L ≠ true := by simp [hne35]
 have h4 : ¬ (L = [3, 7, 7] ∨ L = [3, 8, 8] ∨ L = [3, 9, 9] ∨ L = [3, 10, 10] ∨
     L = [3, 11, 11] ∨ L = [3, 10, 11]) := by
   rintro (h | h | h | h | h | h)
   · exact hne4.1 h
   · exact hne4.2.1 h
   · exact hne4.2.2.1 h
   · exact hne4.2.2.2.1 h
   · exact hne4.2.2.2.2.1 h
   · exact hne4.2.2.2.2.2 h
 have h5 : ¬ (L = [3, 3, 11] ∨ L = [3, 3, 3, 11]) := by rintro (h | h); exact hne5.1 h; exact hne5.2 h
 have h6 : L.any inL = true := List.any_eq_true.mpr ⟨m, hm_mem, hm_in⟩
 have hmx : u3 L = m := by
   obtain ⟨hmem, hin, hle⟩ := Z7 ⟨m, hm_mem, hm_in⟩
   exact le_antisymm (hm_max _ hmem hin) (hle m hm_mem hm_in)
 unfold u5
 rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6, hmx, if_pos rfl, hm_uniq]
 norm_num
private lemma W7 {L : List ℕ}
   (hs : L.Pairwise (· ≤ ·))
   (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
   (hge : ∀ x ∈ L, 3 ≤ x) (hpos : 0 < z4 L)
   {m : ℕ} (hm : 12 ≤ m) (hmem : m ∈ L) :
   (L = [3, 3, 3, m]) ∨
   (∃ a b, 3 ≤ a ∧ a ≤ b ∧ b < m ∧ L = [a, b, m]) := by
 rcases hlen with h3 | h4 | h5
 · rcases List.length_eq_three.mp h3 with ⟨a, b, c, rfl⟩
   simp only [List.pairwise_cons, mem_cons, not_mem_nil, or_false,
     forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
   obtain ⟨⟨hab, hac⟩, hbc⟩ := hs
   have ha3 : 3 ≤ a := hge a (by simp)
   have hcv : z4 [a, b, c] = -1 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
     unfold z4; simp; ring
   rw [hcv] at hpos
   have hb_lt12 : b < 12 := by
     by_contra h; have h12 : 12 ≤ b := by omega
     have h1 := z1 (by omega : 0 < 3) ha3
     have h2 := z1 (by omega : 0 < 12) h12
     have h3' := z1 (by omega : 0 < 12) (h12.trans hbc)
     norm_num at h1 h2 h3'; linarith
   have hm_c : m = c := by
     simp only [mem_cons, not_mem_nil, or_false] at hmem
     rcases hmem with rfl | rfl | rfl <;> omega
   subst hm_c
   right; exact ⟨a, b, ha3, hab, by omega, rfl⟩
 · rcases List.length_eq_four.mp h4 with ⟨a, b, c, d, rfl⟩
   simp only [List.pairwise_cons, mem_cons, not_mem_nil, or_false,
     forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
   obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hs
   have ha3 : 3 ≤ a := hge a (by simp)
   have hcv : z4 [a, b, c, d] = -1 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ := by
     unfold z4; simp; ring
   rw [hcv] at hpos
   have hd_ge12 : 12 ≤ d := by
     simp only [mem_cons, not_mem_nil, or_false] at hmem
     rcases hmem with rfl | rfl | rfl | rfl <;> omega
   have hc_eq3 : c = 3 := by
     by_contra h; have h4' : 4 ≤ c := by omega
     have h1 := z1 (by omega : 0 < 3) ha3
     have h2 := z1 (by omega : 0 < 3) (ha3.trans hab)
     have h3' := z1 (by omega : 0 < 4) h4'
     have h4'' := z1 (by omega : 0 < 12) hd_ge12
     norm_num at h1 h2 h3' h4''; linarith
   have ha_eq3 : a = 3 := by omega
   have hb_eq3 : b = 3 := by omega
   subst ha_eq3; subst hb_eq3; subst hc_eq3
   have hm_d : m = d := by
     simp only [mem_cons, not_mem_nil, or_false] at hmem
     rcases hmem with rfl | rfl | rfl | rfl <;> omega
   subst hm_d; left; rfl
 · exfalso
   rcases l3 h5 with ⟨a, b, c, d, e, rfl⟩
   simp only [List.pairwise_cons, mem_cons, not_mem_nil, or_false,
     forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true] at hs
   obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hs
   have ha3 : 3 ≤ a := hge a (by simp)
   have he12 : 12 ≤ e := by
     simp only [mem_cons, not_mem_nil, or_false] at hmem
     rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
   have hcv : z4 [a, b, c, d, e] =
       -3 / 2 + (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ + (e : ℚ)⁻¹ := by
     unfold z4; simp; ring
   rw [hcv] at hpos
   have h1 := z1 (by omega : 0 < 3) ha3
   have h2 := z1 (by omega : 0 < 3) (ha3.trans hab)
   have h3' := z1 (by omega : 0 < 3) (ha3.trans hac)
   have h4' := z1 (by omega : 0 < 3) (ha3.trans had)
   have h5' := z1 (by omega : 0 < 12) he12
   norm_num at h1 h2 h3' h4' h5'; linarith
private lemma k5 {L : List ℕ}
   (hs : L.Pairwise (· ≤ ·))
   (hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5)
   (hge : ∀ x ∈ L, 3 ≤ x) (hpos : 0 < z4 L)
   {m : ℕ} (hm : 12 ≤ m) (hminL : inL m = true) (hmem : m ∈ L) :
   (L = [4, 5, 17] ∧ m = 17 ∧ y6 L m = 0) ∨
   (L = [4, 5, 19] ∧ m = 19 ∧ y6 L m = -11 / 6384) ∨
   (L = [3, 5, m] ∧ y6 L m = 1 / 2 * (1 / 30 + (m : ℚ)⁻¹ - 1 / 105)) ∨
   (y6 L m = z4 L - 1 / 105) := by
 have hcas := W7 hs hlen hge hpos hm hmem
 by_cases h4517 : L = [4, 5, 17]
 · subst h4517
   have hm17 : m = 17 := by simp at hmem; omega
   subst hm17; left; refine ⟨rfl, rfl, ?_⟩; unfold y6 u5; norm_num
 · by_cases h4518 : L = [4, 5, 18]
   · exfalso; subst h4518; simp at hmem
     have hm18 : m = 18 := by omega
     subst hm18; simp [inL] at hminL
   · by_cases h4519 : L = [4, 5, 19]
     · subst h4519
       have hm19 : m = 19 := by simp at hmem; omega
       subst hm19; right; left; refine ⟨rfl, rfl, ?_⟩
       unfold y6 u5 z4; norm_num
     · by_cases h35m : L = [3, 5, m] ∧ m ≤ 39
       · rcases h35m with ⟨rfl, hm39⟩; right; right; left; refine ⟨rfl, ?_⟩
         unfold y6 u5 z4
         have hn1 : ¬ ([3, 5, m] = [4, 5, 17] ∨ [3, 5, m] = [4, 5, 18]) := by
           rintro (h | h) <;> simp at h
         have hn2 : [3, 5, m] ≠ [4, 5, 19] := by intro h; simp at h
         have h3 : k2 [3, 5, m] = true := by simp [k2, hminL, hm39]
         rw [if_neg hn1, if_neg hn2, if_pos h3, if_pos (Or.inr ⟨hminL, by simp⟩)]
         simp; ring
       · right; right; right
         have hmax : ∀ x ∈ L, inL x = true → x ≤ m := by
           rcases hcas with rfl | ⟨a, b, _, _, hbm, rfl⟩
           · intro x hx _; simp at hx; rcases hx with rfl | rfl <;> omega
           · intro x hx _; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
         have huniq : L.count m = 1 := by
           rcases hcas with rfl | ⟨a, b, _, hab, hbm, rfl⟩
           · simp [show (3 : ℕ) ≠ m by omega]
           · simp [show a ≠ m by omega, show b ≠ m by omega]
         have hne35 : k2 L = false := by
           rcases hcas with rfl | ⟨a, b, _, _, _, rfl⟩
           · rfl
           · by_cases ha3 : a = 3
             · subst ha3
               by_cases hb5 : b = 5
               · subst hb5; have hgt : ¬ (m ≤ 39) := fun h => h35m ⟨rfl, h⟩; unfold k2; simp [hgt]
               · unfold k2; simp [hb5]
             · unfold k2; simp [ha3]
         have hne4 : L ≠ [3, 7, 7] ∧ L ≠ [3, 8, 8] ∧ L ≠ [3, 9, 9] ∧ L ≠ [3, 10, 10] ∧
             L ≠ [3, 11, 11] ∧ L ≠ [3, 10, 11] := by
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro he; rw [he] at hmem; simp at hmem; omega)
         have hne5 : L ≠ [3, 3, 11] ∧ L ≠ [3, 3, 3, 11] := by
           refine ⟨?_, ?_⟩ <;> (intro he; rw [he] at hmem; simp at hmem; omega)
         have hdw := Y6 hs hminL hmem hmax huniq
           ⟨h4517, h4518, h4519⟩ hne35 hne4 hne5
         unfold y6; rw [hdw, one_mul]
private lemma z9 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk12 : 12 ≤ k) [NeZero k] (i : ZMod k) :
   let v := (z5 r a k i).fst
   let s1 := z0 r a k (i - 1)
   let s2 := z0 r a k i
   (Nat.card (G.neighborSet v) = 4 ∧ s1 = 3 ∧ s2 = 3 ∧ k8 r v = [3, 3, 3, k]) ∨
   (Nat.card (G.neighborSet v) = 3 ∧ (k8 r v).Perm [s1, s2, k] ∧
     z4 (k8 r v) = -1 / 2 + (s1 : ℚ)⁻¹ + (s2 : ℚ)⁻¹ + (k : ℚ)⁻¹) := by
 have hk0 : 0 < k := by omega
 have hs := v9 r a k hka hk0 i
 set v := (z5 r a k i).fst
 have hlen : (k8 r v).length = 3 ∨ (k8 r v).length = 4 ∨ (k8 r v).length = 5 := by
   rw [v6]; have := hmin v; have := k7 r hf hk v; omega
 have hge : ∀ x ∈ k8 r v, 3 ≤ x := fun x hx => by
   obtain ⟨d, _, rfl⟩ := (v4 r v x).mp hx; exact hf d
 have hpos : 0 < z4 (k8 r v) := by rw [← z8]; exact hk v
 have hmem : k ∈ k8 r v := (v4 r v k).mpr ⟨z5 r a k i, rfl, hs.1⟩
 have hcas := W7 (k3 r v) hlen hge hpos hk12 hmem
 rcases v5 r hr hmin hf hmax hk (z5 r a k i) with ⟨h3, hp⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
 · right
   rw [hs.1, hs.2.1, hs.2.2] at hp
   have hp' : (k8 r v).Perm [z0 r a k (i - 1), z0 r a k i, k] :=
     hp.trans u4.1
   refine ⟨h3, hp', ?_⟩
   rw [y9 hp']; unfold z4; simp; ring
 · left
   have hfv : k8 r v = [3, 3, 3, k] := by
     rcases hcas with h | ⟨a1, b1, _, _, _, h⟩
     · exact h
     · exfalso; have hlen4 : (k8 r v).length = 4 := by rw [v6]; exact h4
       rw [h] at hlen4; simp at hlen4
   rw [hs.1, hs.2.1, hs.2.2, hfv] at hp
   have hs1_in : z0 r a k (i - 1) ∈ ([3, 3, 3, k] : List ℕ) := hp.mem_iff.mpr (by simp)
   have hs2_in : z0 r a k i ∈ ([3, 3, 3, k] : List ℕ) := hp.mem_iff.mpr (by simp)
   have hs1_ne : z0 r a k (i - 1) ≠ k := by
     intro he
     have hc2 : 2 ≤ ([k, z0 r a k i, Fz r (r (r (z5 r a k i))),
         z0 r a k (i - 1)] : List ℕ).count k := by
       rw [he]; simp
     rw [← hp.count_eq] at hc2
     simp [show (3 : ℕ) ≠ k by omega] at hc2
   have hs2_ne : z0 r a k i ≠ k := by
     intro he
     have hc2 : 2 ≤ ([k, z0 r a k i, Fz r (r (r (z5 r a k i))),
         z0 r a k (i - 1)] : List ℕ).count k := by
       rw [he]; simp
     rw [← hp.count_eq] at hc2
     simp [show (3 : ℕ) ≠ k by omega] at hc2
   simp only [mem_cons, not_mem_nil, or_false] at hs1_in hs2_in
   have hs1_3 : z0 r a k (i - 1) = 3 := by rcases hs1_in with h | h | h | h <;> omega
   have hs2_3 : z0 r a k i = 3 := by rcases hs2_in with h | h | h | h <;> omega
   exact ⟨h4, hs1_3, hs2_3, hfv⟩
 · exfalso
   have hlen5 : (k8 r v).length = 5 := by rw [v6]; exact h5
   rcases hcas with h | ⟨_, _, _, _, _, h⟩ <;> (rw [h] at hlen5; simp at hlen5)
private lemma K2 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk40 : k = 40 ∨ k = 41)
   (hcrowd : (univ.filter (fun e : G.Dart =>
     (Fp r).SameCycle a e ∧ k8 r e.fst = [3, 7, k])).card ≤ 25) :
   0 < k9 r a := by
 classical
 have hk0 : 0 < k := by omega
 have : NeZero k := ⟨by omega⟩
 have hk12 : 12 ≤ k := by omega
 have hkinL : inL k = true := by rcases hk40 with rfl | rfl <;> decide
 rw [u9 r a k hka hk0]
 let S := univ.filter (fun i : ZMod k => k8 r (z5 r a k i).fst = [3, 7, k])
 have hScard : S.card ≤ 25 := by
   have heq : S.card = (univ.filter (fun e : G.Dart =>
       (Fp r).SameCycle a e ∧ k8 r e.fst = [3, 7, k])).card := by
     apply card_bij (fun i _ => z5 r a k i)
     · intro i hi
       exact mem_filter.mpr ⟨mem_univ _, Z5 i, (mem_filter.mp hi).2⟩
     · intro i _ j _ h; exact U8 hka hk0 h
     · intro e he
       obtain ⟨hsc, hfv⟩ := (mem_filter.mp he).2
       have hcard : (univ.filter (fun y => (Fp r).SameCycle a y)).card = k := by
         rw [← g0]; exact hka
       obtain ⟨_, _, _, hiff⟩ := j3 (Fp r) a
       rw [hcard] at hiff
       obtain ⟨t, ht, rfl⟩ := (hiff e).mp hsc
       refine ⟨(t : ZMod k), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
       · unfold z5; rw [val_natCast, Nat.mod_eq_of_lt ht]; exact hfv
       · unfold z5; rw [val_natCast, Nat.mod_eq_of_lt ht]
   omega
 have hterm : ∀ i : ZMod k,
     (if i ∈ S then (k : ℚ)⁻¹ - 1 / 42 - 1 / 105 else (k : ℚ)⁻¹ - 1 / 105) ≤
       y0 r (z5 r a k i) := by
   intro i
   have hin : 0 ≤ w9 r (z5 r a k i) := v7 r _
   unfold y0
   have hdir : (if i ∈ S then (k : ℚ)⁻¹ - 1 / 42 - 1 / 105 else (k : ℚ)⁻¹ - 1 / 105) ≤
       y5 r (z5 r a k i) := by
     unfold y5
     rw [w0 hka i]
     set L := k8 r (z5 r a k i).fst
     have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a k i).fst
     have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
       rw [v6]; have := hmin (z5 r a k i).fst; have := k7 r hf hk (z5 r a k i).fst; omega
     have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
       obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
     have hpos : 0 < z4 L := by rw [← z8]; exact hk _
     have hmem : k ∈ L := (v4 r _ k).mpr ⟨z5 r a k i, rfl, w0 hka i⟩
     by_cases hiS : i ∈ S
     · rw [if_pos hiS]
       have hL : L = [3, 7, k] := (mem_filter.mp hiS).2
       rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
         ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ | hdv
       · rw [hL] at h; simp at h
       · rw [hL] at h; simp at h
       · rw [hL] at h; simp at h
       · rw [hdv, hL]; unfold z4; simp; ring_nf; linarith
     · rw [if_neg hiS]
       have hLne : L ≠ [3, 7, k] := fun h => hiS (mem_filter.mpr ⟨mem_univ i, h⟩)
       rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
         ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨_, hdv⟩ | hdv
       · omega
       · omega
       · rw [hdv]; rcases hk40 with rfl | rfl <;> norm_num
       · rw [hdv]
         rcases W7 hLs hlen hge hpos hk12 hmem with h4 | ⟨a1, b1, ha1, hab1, hb1m, h3⟩
         · rw [h4]; unfold z4; simp; ring_nf; linarith
         · rw [h3]; unfold z4; simp
           have hinv : (0 : ℚ) ≤ -1 / 2 + (a1 : ℚ)⁻¹ + (b1 : ℚ)⁻¹ := by
             have ha_le4 : a1 ≤ 4 := by
               by_contra h; have h5 : 5 ≤ a1 := by omega
               rw [h3] at hpos; unfold z4 at hpos; simp at hpos
               have h1 := z1 (by omega : 0 < 5) h5
               have h2 := z1 (by omega : 0 < 5) (h5.trans hab1)
               have h3' := z1 (by omega : 0 < 40) (by omega : 40 ≤ k)
               norm_num at h1 h2 h3'; linarith
             interval_cases a1
             · have hb_le6 : b1 ≤ 6 := by
                 by_contra h; have h7 : 7 ≤ b1 := by omega
                 by_cases hb7 : b1 = 7
                 · subst hb7; exact hLne h3
                 · have h8 : 8 ≤ b1 := by omega
                   rw [h3] at hpos; unfold z4 at hpos; simp at hpos
                   have h1 := z1 (by omega : 0 < 8) h8
                   have h2 := z1 (by omega : 0 < 40) (by omega : 40 ≤ k)
                   norm_num at h1 h2; linarith
               have := z1 (by omega : 0 < b1) hb_le6
               norm_num at this; linarith
             · have hb_eq4 : b1 = 4 := by
                 by_contra h; have h5 : 5 ≤ b1 := by omega
                 rw [h3] at hpos; unfold z4 at hpos; simp at hpos
                 have h1 := z1 (by omega : 0 < 5) h5
                 have h2 := z1 (by omega : 0 < 40) (by omega : 40 ≤ k)
                 norm_num at h1 h2; linarith
               subst hb_eq4; norm_num
           linarith
   linarith
 have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (ZMod k))) => hterm i)
 have heval : (∑ i : ZMod k, if i ∈ S then (k : ℚ)⁻¹ - 1 / 42 - 1 / 105 else (k : ℚ)⁻¹ - 1 / 105) =
     (S.card : ℚ) * ((k : ℚ)⁻¹ - 1 / 42 - 1 / 105) +
     ((k - S.card : ℕ) : ℚ) * ((k : ℚ)⁻¹ - 1 / 105) := by
   rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
   have h1 : (univ.filter (fun i : ZMod k => i ∈ S)).card = S.card := by
     congr 1; ext i; simp
   have h2 : (univ.filter (fun i : ZMod k => i ∉ S)).card = k - S.card := by
     have hdisj : Disjoint (univ.filter (fun i : ZMod k => i ∈ S)) (univ.filter (fun i : ZMod k => i ∉ S)) := by
       rw [disjoint_left]; intro i hi1 hi2
       exact (mem_filter.mp hi2).2 (mem_filter.mp hi1).2
     have hunion : univ.filter (fun i : ZMod k => i ∈ S) ∪ univ.filter (fun i : ZMod k => i ∉ S) = univ := by
       ext i; simp [em]
     have hadd := card_union_of_disjoint hdisj
     rw [hunion, card_univ, ZMod.card, h1] at hadd; omega
   rw [h1, h2]
 rw [heval] at hsum
 have hS_le_k : S.card ≤ k := by omega
 have hSq : (S.card : ℚ) ≤ 25 := by exact_mod_cast hScard
 have hsubq : ((k - S.card : ℕ) : ℚ) = (k : ℚ) - (S.card : ℚ) := Nat.cast_sub hS_le_k
 rw [hsubq] at hsum
 rcases hk40 with rfl | rfl <;> norm_num at hsum <;> linarith
private lemma K3 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk1 : 31 ≤ k) (hk2 : k ≤ 39)
   (hex : ∃ i0 : ZMod k, y5 r (z5 r a k i0) < 0) :
   0 < k9 r a := by
 have hk0 : 0 < k := by omega
 have : NeZero k := ⟨by omega⟩
 have hk12 : 12 ≤ k := by omega
 have hkinL : inL k = true := by unfold inL; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; first | (right; exact ⟨hk1, by omega⟩) | (left; right; exact ⟨hk1, hk2⟩)
 rw [u9 r a k hka hk0]
 let P : ZMod k → ℚ := fun i =>
   if z0 r a k (i - 1) = 3 ∧ z0 r a k i = 7 then 1 / 125
   else if z0 r a k (i - 1) = 3 ∧ z0 r a k i ≠ 7 then -1 / 125
   else 0
 rw [m8 _ P]
 have hside_le7 : ∀ i : ZMod k, z0 r a k (i - 1) = 7 → z0 r a k i = 3 := by
   intro i h7
   rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, hp, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a k i := by have := hf (z5 r a k i).symm; change 3 ≤ z0 r a k i at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a k i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h7] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     have h2 := z1 (by omega : 0 < 31) hk1
     norm_num at h1 h2; linarith
 have hside_le7' : ∀ i : ZMod k, z0 r a k i = 7 → z0 r a k (i - 1) = 3 := by
   intro i h7
   rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, hp, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a k (i - 1) := by have := hf (z5 r a k (i - 1)).symm; change 3 ≤ z0 r a k (i - 1) at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a k i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h7] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     have h2 := z1 (by omega : 0 < 31) hk1
     norm_num at h1 h2; linarith
 have hdir_bound : ∀ i : ZMod k,
     (if z0 r a k (i - 1) = 7 ∨ z0 r a k i = 7 then -1 / 130 else 22 / 1365) ≤ y5 r (z5 r a k i) := by
   intro i
   unfold y5; rw [w0 hka i]
   set L := k8 r (z5 r a k i).fst
   have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a k i).fst
   have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
     rw [v6]; have := hmin (z5 r a k i).fst; have := k7 r hf hk (z5 r a k i).fst; omega
   have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
     obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
   have hpos : 0 < z4 L := by rw [← z8]; exact hk _
   have hmem : k ∈ L := (v4 r _ k).mpr ⟨z5 r a k i, rfl, w0 hka i⟩
   have hkinv : (1 / 39 : ℚ) ≤ (k : ℚ)⁻¹ := by simpa using z1 (by omega : 0 < k) hk2
   rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
     ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
   · omega
   · omega
   · split_ifs
     · rw [hdv]; norm_num; linarith
     · rw [hdv]; norm_num; linarith
   · rw [hdv]
     rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
     · change L = _ at hfv; rw [hfv]; unfold z4; simp; split_ifs <;> linarith
     · change z4 L = _ at hcv; rw [hcv]
       by_cases h7 : z0 r a k (i - 1) = 7 ∨ z0 r a k i = 7
       · rw [if_pos h7]
         rcases h7 with h7l | h7r
         · rw [h7l, hside_le7 i h7l]; norm_num; linarith
         · rw [h7r, hside_le7' i h7r]; norm_num; linarith
       · rw [if_neg h7]
         have h1ne : z0 r a k (i - 1) ≠ 7 := fun h => h7 (Or.inl h)
         have h2ne : z0 r a k i ≠ 7 := fun h => h7 (Or.inr h)
         have hs1_3 : 3 ≤ z0 r a k (i - 1) := hf _
         have hs2_3 : 3 ≤ z0 r a k i := hf _
         have hinv0 : (0 : ℚ) ≤ -1 / 2 + (z0 r a k (i - 1) : ℚ)⁻¹ + (z0 r a k i : ℚ)⁻¹ := by
           by_cases h1 : z0 r a k (i - 1) = 3
           · rw [h1]
             have h2_le6 : z0 r a k i ≤ 6 := by
               by_contra h; have h8 : 8 ≤ z0 r a k i := by omega
               rw [hcv, h1] at hpos
               have ha1 := z1 (by omega : 0 < 8) h8
               have ha2 := z1 (by omega : 0 < 31) hk1
               norm_num at ha1 ha2; linarith
             have := z1 (u6 r hf a k i) h2_le6
             norm_num at this; linarith
           · by_cases h2 : z0 r a k i = 3
             · rw [h2]
               have h1_le6 : z0 r a k (i - 1) ≤ 6 := by
                 by_contra h; have h8 : 8 ≤ z0 r a k (i - 1) := by omega
                 rw [hcv, h2] at hpos
                 have ha1 := z1 (by omega : 0 < 8) h8
                 have ha2 := z1 (by omega : 0 < 31) hk1
                 norm_num at ha1 ha2; linarith
               have := z1 (u6 r hf a k (i - 1)) h1_le6
               norm_num at this; linarith
             · have h1_eq4 : z0 r a k (i - 1) = 4 := by
                 by_contra h; have h5 : 5 ≤ z0 r a k (i - 1) := by omega
                 have h4 : 4 ≤ z0 r a k i := by omega
                 rw [hcv] at hpos
                 have ha1 := z1 (by omega : 0 < 5) h5
                 have ha2 := z1 (by omega : 0 < 4) h4
                 have ha3 := z1 (by omega : 0 < 31) hk1
                 norm_num at ha1 ha2 ha3; linarith
               have h2_eq4 : z0 r a k i = 4 := by
                 by_contra h; have h5 : 5 ≤ z0 r a k i := by omega
                 rw [hcv, h1_eq4] at hpos
                 have ha2 := z1 (by omega : 0 < 5) h5
                 have ha3 := z1 (by omega : 0 < 31) hk1
                 norm_num at ha2 ha3; linarith
               rw [h1_eq4, h2_eq4]; norm_num
         linarith
 have hstep : ∀ i : ZMod k,
     0 < y0 r (z5 r a k i) + P i - P (i + 1) := by
   intro i
   have hd := hdir_bound i
   have hin : 0 ≤ w9 r (z5 r a k i) := v7 r _
   unfold y0
   by_cases h1 : z0 r a k (i - 1) = 7
   · have h2 : z0 r a k i = 3 := hside_le7 i h1
     rw [if_pos (Or.inl h1)] at hd
     have hPi : P i = 0 := by simp [P, h1]
     by_cases h3 : z0 r a k (i + 1) = 7
     · have hPi1 : P (i + 1) = 1 / 125 := by simp [P, h2, h3]
       have hab := g9 r hr hmin hf hmax hk a k hka hk12 i 7 (Or.inl rfl) h1 h2 h3
       unfold z4 at hab; simp at hab
       rw [hPi, hPi1, hab]; norm_num; linarith
     · have hPi1 : P (i + 1) = -1 / 125 := by simp [P, h2, h3]
       rw [hPi, hPi1]; linarith
   · by_cases h2 : z0 r a k i = 7
     · have h1' : z0 r a k (i - 1) = 3 := hside_le7' i h2
       rw [if_pos (Or.inr h2)] at hd
       have hPi : P i = 1 / 125 := by simp [P, h1', h2]
       have hPi1 : P (i + 1) = 0 := by simp [P, h2]
       rw [hPi, hPi1]; linarith
     · rw [if_neg (by tauto)] at hd
       have hPi : -1 / 125 ≤ P i := by simp only [P]; split_ifs <;> norm_num
       have hPi1 : P (i + 1) ≤ 1 / 125 := by simp only [P]; split_ifs <;> norm_num
       linarith
 exact Finset.sum_pos (fun i _ => hstep i) Finset.univ_nonempty
private lemma K4 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk1 : 20 ≤ k) (hk2 : k ≤ 23) :
   0 < k9 r a := by
 have hk0 : 0 < k := by omega
 have : NeZero k := ⟨by omega⟩
 have hk12 : 12 ≤ k := by omega
 have hkinL : inL k = true := by unfold inL; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; first | (right; exact ⟨hk1, by omega⟩) | (left; right; exact ⟨hk1, hk2⟩)
 rw [u9 r a k hka hk0]
 let P : ZMod k → ℚ := fun i =>
   if z0 r a k (i - 1) = 3 ∧ z0 r a k i = 8 then 1 / 110
   else if z0 r a k (i - 1) = 3 ∧ z0 r a k i ≠ 8 then -1 / 120
   else 0
 rw [m8 _ P]
 have hside_8 : ∀ i : ZMod k, z0 r a k (i - 1) = 8 → z0 r a k i = 3 := by
   intro i h8
   rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a k i := by have := hf (z5 r a k i).symm; change 3 ≤ z0 r a k i at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a k i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h8] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     have h2 := z1 (by omega : 0 < 20) hk1
     norm_num at h1 h2; linarith
 have hside_8' : ∀ i : ZMod k, z0 r a k i = 8 → z0 r a k (i - 1) = 3 := by
   intro i h8
   rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a k (i - 1) := by have := hf (z5 r a k (i - 1)).symm; change 3 ≤ z0 r a k (i - 1) at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a k i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h8] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     have h2 := z1 (by omega : 0 < 20) hk1
     norm_num at h1 h2; linarith
 have hdir_bound : ∀ i : ZMod k,
     (if z0 r a k (i - 1) = 8 ∨ z0 r a k i = 8 then -149 / 19320
      else if z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3 then 82 / 2415
      else if z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3 then 82 / 2415
      else 7 / 690) ≤ y5 r (z5 r a k i) := by
   intro i
   unfold y5; rw [w0 hka i]
   set L := k8 r (z5 r a k i).fst
   have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a k i).fst
   have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
     rw [v6]; have := hmin (z5 r a k i).fst; have := k7 r hf hk (z5 r a k i).fst; omega
   have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
     obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
   have hpos : 0 < z4 L := by rw [← z8]; exact hk _
   have hmem : k ∈ L := (v4 r _ k).mpr ⟨z5 r a k i, rfl, w0 hka i⟩
   have hkinv : (1 / 23 : ℚ) ≤ (k : ℚ)⁻¹ := by simpa using z1 (by omega : 0 < k) hk2
   rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
     ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
   · omega
   · omega
   · rw [hdv]
     have hne33 : ¬ (z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3) := by
       rintro ⟨h1, h2⟩
       rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
       · change L = _ at hfv; rw [h35] at hfv; simp at hfv
       · change L.Perm _ at hp; rw [h1, h2, h35] at hp
         have hc := hp.count_eq (a := 5); simp [show k ≠ 5 by omega] at hc
     have hne_both : ¬ (z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3) := by
       rintro ⟨h1, h2⟩
       rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, hp, _⟩
       · exact h1 h3
       · change L.Perm _ at hp; rw [h35] at hp
         have h3m : 3 ∈ [z0 r a k (i - 1), z0 r a k i, k] := hp.mem_iff.mp (by simp)
         simp only [mem_cons, not_mem_nil, or_false] at h3m
         rcases h3m with h | h | h <;> omega
     by_cases h_a : z0 r a k (i - 1) = 8 ∨ z0 r a k i = 8
     · rw [if_pos h_a]; norm_num; linarith
     · rw [if_neg h_a, if_neg hne33, if_neg hne_both]; norm_num; linarith
   · rw [hdv]
     rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
     · change L = _ at hfv; rw [hfv]; unfold z4; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; linarith
     · change z4 L = _ at hcv; rw [hcv]
       by_cases h8 : z0 r a k (i - 1) = 8 ∨ z0 r a k i = 8
       · rw [if_pos h8]
         rcases h8 with h8l | h8r
         · rw [h8l, hside_8 i h8l]; norm_num; linarith
         · rw [h8r, hside_8' i h8r]; norm_num; linarith
       · rw [if_neg h8]
         have h1ne : z0 r a k (i - 1) ≠ 8 := fun h => h8 (Or.inl h)
         have h2ne : z0 r a k i ≠ 8 := fun h => h8 (Or.inr h)
         by_cases h33 : z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3
         · rw [if_pos h33, h33.1, h33.2]; norm_num; linarith
         · rw [if_neg h33]
           by_cases hnn : z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3
           · rw [if_pos hnn]
             have hs1_3 : 3 ≤ z0 r a k (i - 1) := hf _; have hs2_3 : 3 ≤ z0 r a k i := hf _
             have h1_4 : z0 r a k (i - 1) = 4 := by
               by_contra h; have h5 : 5 ≤ z0 r a k (i - 1) := by omega
               have h4 : 4 ≤ z0 r a k i := by omega
               rw [hcv] at hpos
               have ha1 := z1 (by omega : 0 < 5) h5
               have ha2 := z1 (by omega : 0 < 4) h4
               have ha3 := z1 (by omega : 0 < 20) hk1
               norm_num at ha1 ha2 ha3; linarith
             have h2_4 : z0 r a k i = 4 := by
               by_contra h; have h5 : 5 ≤ z0 r a k i := by omega
               rw [hcv, h1_4] at hpos
               have ha2 := z1 (by omega : 0 < 5) h5
               have ha3 := z1 (by omega : 0 < 20) hk1
               norm_num at ha2 ha3; linarith
             rw [h1_4, h2_4]; norm_num; linarith
           · rw [if_neg hnn]
             have h3_or : z0 r a k (i - 1) = 3 ∨ z0 r a k i = 3 := by tauto
             rcases h3_or with h1 | h2
             · have h2_le7 : z0 r a k i ≤ 7 := by
                 by_contra h; have h9 : 9 ≤ z0 r a k i := by omega
                 rw [hcv, h1] at hpos
                 have ha1 := z1 (by omega : 0 < 9) h9
                 have ha2 := z1 (by omega : 0 < 20) hk1
                 norm_num at ha1 ha2; linarith
               have := z1 (u6 r hf a k i) h2_le7
               rw [h1]; norm_num at this; linarith
             · have h1_le7 : z0 r a k (i - 1) ≤ 7 := by
                 by_contra h; have h9 : 9 ≤ z0 r a k (i - 1) := by omega
                 rw [hcv, h2] at hpos
                 have ha1 := z1 (by omega : 0 < 9) h9
                 have ha2 := z1 (by omega : 0 < 20) hk1
                 norm_num at ha1 ha2; linarith
               have := z1 (u6 r hf a k (i - 1)) h1_le7
               rw [h2]; norm_num at this; linarith
 have hstep : ∀ i : ZMod k, 0 < y0 r (z5 r a k i) + P i - P (i + 1) := by
   intro i
   have hd := hdir_bound i
   have hin : 0 ≤ w9 r (z5 r a k i) := v7 r _
   unfold y0
   by_cases h1 : z0 r a k (i - 1) = 8
   · have h2 : z0 r a k i = 3 := hside_8 i h1
     rw [if_pos (Or.inl h1)] at hd
     have hPi : P i = 0 := by simp [P, h1]
     by_cases h3 : z0 r a k (i + 1) = 8
     · have hPi1 : P (i + 1) = 1 / 110 := by simp [P, h2, h3]
       have hab := g9 r hr hmin hf hmax hk a k hka hk12 i 8 (Or.inr (Or.inl rfl)) h1 h2 h3
       unfold z4 at hab; simp at hab
       rw [hPi, hPi1, hab]; norm_num; linarith
     · have hPi1 : P (i + 1) = -1 / 120 := by simp [P, h2, h3]
       rw [hPi, hPi1]; linarith
   · by_cases h2 : z0 r a k i = 8
     · have h1' : z0 r a k (i - 1) = 3 := hside_8' i h2
       rw [if_pos (Or.inr h2)] at hd
       have hPi : P i = 1 / 110 := by simp [P, h1', h2]
       have hPi1 : P (i + 1) = 0 := by simp [P, h2]
       rw [hPi, hPi1]; linarith
     · rw [if_neg (by tauto)] at hd
       by_cases h33 : z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3
       · rw [if_pos h33] at hd
         have hPi : P i = -1 / 120 := by simp [P, h33.1, h33.2]
         have hPi1 : P (i + 1) ≤ 1 / 110 := by simp only [P]; split_ifs <;> norm_num
         rw [hPi]; linarith
       · rw [if_neg h33] at hd
         by_cases hnn : z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3
         · rw [if_pos hnn] at hd
           have hPi : P i = 0 := by simp [P, hnn.1]
           have hPi1 : P (i + 1) = 0 := by simp [P, hnn.2]
           rw [hPi, hPi1]; linarith
         · rw [if_neg hnn] at hd
           by_cases h1_3 : z0 r a k (i - 1) = 3
           · have h2_ne3 : z0 r a k i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
             have hPi : P i = -1 / 120 := by simp [P, h1_3, h2]
             have hPi1 : P (i + 1) = 0 := by simp [P, h2_ne3]
             rw [hPi, hPi1]; linarith
           · have h2_3 : z0 r a k i = 3 := by tauto
             have hPi : P i = 0 := by simp [P, h1_3]
             have hPi1 : P (i + 1) ≤ 1 / 110 := by simp only [P]; split_ifs <;> norm_num
             rw [hPi]; linarith
 exact Finset.sum_pos (fun i _ => hstep i) Finset.univ_nonempty
private lemma c6 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk16 : k = 16 ∨ k = 17) [NeZero k]
   (hside_9 : ∀ i : ZMod k, z0 r a k (i - 1) = 9 → z0 r a k i = 3)
   (hside_9' : ∀ i : ZMod k, z0 r a k i = 9 → z0 r a k (i - 1) = 3)
   (i : ZMod k) :
   (if z0 r a k (i - 1) = 9 ∨ z0 r a k i = 9 then -67 / 10710
    else if z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3 then 88 / 1785
    else if z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3 then 0
    else 109 / 14280) ≤ y5 r (z5 r a k i) := by
 have hk12 : 12 ≤ k := by omega
 have hkinL : inL k = true := by rcases hk16 with rfl | rfl <;> decide
 unfold y5; rw [w0 hka i]
 set L := k8 r (z5 r a k i).fst
 have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a k i).fst
 have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
   rw [v6]; have := hmin (z5 r a k i).fst; have := k7 r hf hk (z5 r a k i).fst; omega
 have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
   obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
 have hpos : 0 < z4 L := by rw [← z8]; exact hk _
 have hmem : k ∈ L := (v4 r _ k).mpr ⟨z5 r a k i, rfl, w0 hka i⟩
 have hkinv : (1 / 17 : ℚ) ≤ (k : ℚ)⁻¹ := by simpa using z1 (by omega : 0 < k) (by omega : k ≤ 17)
 rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
   ⟨h45, _, hdv⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
 · rw [hdv]
   have hnn : z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3 ∧ z0 r a k (i - 1) ≠ 9 ∧ z0 r a k i ≠ 9 := by
     rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
     · change L = _ at hfv; rw [h45] at hfv; simp at hfv
     · change L.Perm _ at hp; rw [h45] at hp
       have h1m : z0 r a k (i - 1) ∈ ([4, 5, 17] : List ℕ) := hp.mem_iff.mpr (by simp)
       have h2m : z0 r a k i ∈ ([4, 5, 17] : List ℕ) := hp.mem_iff.mpr (by simp)
       simp only [mem_cons, not_mem_nil, or_false] at h1m h2m
       refine ⟨?_, ?_, ?_, ?_⟩ <;> (rcases h1m with h | h | h <;> rcases h2m with h' | h' | h' <;> omega)
   rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hnn.1, hnn.2.1⟩]
 · omega
 · rw [hdv]
   have hne33 : ¬ (z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3) := by
     rintro ⟨h1, h2⟩
     rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
     · change L = _ at hfv; rw [h35] at hfv; simp at hfv
     · change L.Perm _ at hp; rw [h1, h2, h35] at hp; have hc := hp.count_eq (a := 5); simp [show k ≠ 5 by omega] at hc
   by_cases h_a : z0 r a k (i - 1) = 9 ∨ z0 r a k i = 9
   · rw [if_pos h_a]; norm_num; linarith
   · rw [if_neg h_a, if_neg hne33]
     by_cases h_c : z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3
     · rw [if_pos h_c]; norm_num; linarith
     · rw [if_neg h_c]; norm_num; linarith
 · rw [hdv]
   rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
   · change L = _ at hfv; rw [hfv]; unfold z4; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; linarith
   · change z4 L = _ at hcv; rw [hcv]
     by_cases h9 : z0 r a k (i - 1) = 9 ∨ z0 r a k i = 9
     · rw [if_pos h9]
       rcases h9 with h9l | h9r
       · rw [h9l, hside_9 i h9l]; norm_num; linarith
       · rw [h9r, hside_9' i h9r]; norm_num; linarith
     · rw [if_neg h9]
       have h1ne : z0 r a k (i - 1) ≠ 9 := fun h => h9 (Or.inl h)
       have h2ne : z0 r a k i ≠ 9 := fun h => h9 (Or.inr h)
       by_cases h33 : z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3
       · rw [if_pos h33, h33.1, h33.2]; norm_num; linarith
       · rw [if_neg h33]
         by_cases hnn : z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3
         · rw [if_pos hnn]
           have hs1_3 : 3 ≤ z0 r a k (i - 1) := hf _; have hs2_3 : 3 ≤ z0 r a k i := hf _
           have hinv45 : (1 / 4 : ℚ) + 1 / 5 ≤ (z0 r a k (i - 1) : ℚ)⁻¹ + (z0 r a k i : ℚ)⁻¹ := by
             have ha_le4 : z0 r a k (i - 1) ≤ 4 ∨ z0 r a k i ≤ 4 := by
               by_contra h; push Not at h
               rw [hcv] at hpos
               have ha1 := z1 (by omega : 0 < 5) (by omega : 5 ≤ z0 r a k (i - 1))
               have ha2 := z1 (by omega : 0 < 5) (by omega : 5 ≤ z0 r a k i)
               have ha3 := z1 (by omega : 0 < 16) (by omega : 16 ≤ k)
               norm_num at ha1 ha2 ha3; linarith
             rcases ha_le4 with h1 | h2
             · have h1_4 : z0 r a k (i - 1) = 4 := by omega
               have h2_le5 : z0 r a k i ≤ 5 := by
                 by_contra h; have h6 : 6 ≤ z0 r a k i := by omega
                 rw [hcv, h1_4] at hpos
                 have ha2 := z1 (by omega : 0 < 6) h6
                 have ha3 := z1 (by omega : 0 < 16) (by omega : 16 ≤ k)
                 norm_num at ha2 ha3; linarith
               have := z1 (u6 r hf a k i) h2_le5
               rw [h1_4]; norm_num at this; linarith
             · have h2_4 : z0 r a k i = 4 := by omega
               have h1_le5 : z0 r a k (i - 1) ≤ 5 := by
                 by_contra h; have h6 : 6 ≤ z0 r a k (i - 1) := by omega
                 rw [hcv, h2_4] at hpos
                 have ha1 := z1 (by omega : 0 < 6) h6
                 have ha3 := z1 (by omega : 0 < 16) (by omega : 16 ≤ k)
                 norm_num at ha1 ha3; linarith
               have := z1 (u6 r hf a k (i - 1)) h1_le5
               rw [h2_4]; norm_num at this; linarith
           rcases hk16 with rfl | rfl
           · norm_num; linarith
           · have hne45 : ¬ ((z0 r a 17 (i - 1) = 4 ∧ z0 r a 17 i = 5) ∨ (z0 r a 17 (i - 1) = 5 ∧ z0 r a 17 i = 4)) := by
               rintro (⟨ha4, hb5⟩ | ⟨ha5, hb4⟩)
               · rcases z9 r hr hmin hf hmax hk a 17 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, hp, _⟩
                 · omega
                 · change L.Perm _ at hp; rw [ha4, hb5] at hp
                   have heq : L = [4, 5, 17] := z3 hLs (by decide) hp
                   rw [heq] at hdv; unfold y6 u5 z4 at hdv; norm_num at hdv
               · rcases z9 r hr hmin hf hmax hk a 17 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, hp, _⟩
                 · omega
                 · change L.Perm _ at hp; rw [ha5, hb4] at hp
                   have heq : L = [4, 5, 17] := z3 hLs (by decide) (hp.trans u4.2.2.2.2)
                   rw [heq] at hdv; unfold y6 u5 z4 at hdv; norm_num at hdv
             have h44 : z0 r a 17 (i - 1) = 4 ∧ z0 r a 17 i = 4 := by
               have hle4 : z0 r a 17 (i - 1) ≤ 4 ∨ z0 r a 17 i ≤ 4 := by
                 by_contra h; push Not at h
                 rw [hcv] at hpos
                 have ha1 := z1 (by omega : 0 < 5) (by omega : 5 ≤ z0 r a 17 (i - 1))
                 have ha2 := z1 (by omega : 0 < 5) (by omega : 5 ≤ z0 r a 17 i)
                 norm_num at ha1 ha2; linarith
               rcases hle4 with h1 | h2
               · have h1_4 : z0 r a 17 (i - 1) = 4 := by omega
                 have h2_le5 : z0 r a 17 i ≤ 5 := by
                   by_contra h; have h6 : 6 ≤ z0 r a 17 i := by omega
                   rw [hcv, h1_4] at hpos
                   have ha2 := z1 (by omega : 0 < 6) h6; norm_num at ha2; linarith
                 omega
               · have h2_4 : z0 r a 17 i = 4 := by omega
                 have h1_le5 : z0 r a 17 (i - 1) ≤ 5 := by
                   by_contra h; have h6 : 6 ≤ z0 r a 17 (i - 1) := by omega
                   rw [hcv, h2_4] at hpos
                   have ha1 := z1 (by omega : 0 < 6) h6; norm_num at ha1; linarith
                 omega
             rw [h44.1, h44.2]; norm_num
         · rw [if_neg hnn]
           have h3_or : z0 r a k (i - 1) = 3 ∨ z0 r a k i = 3 := by tauto
           rcases h3_or with h1 | h2
           · have h2_le8 : z0 r a k i ≤ 8 := by
               by_contra h; have h10 : 10 ≤ z0 r a k i := by omega
               rw [hcv, h1] at hpos
               have ha1 := z1 (by omega : 0 < 10) h10
               have ha2 := z1 (by omega : 0 < 16) (by omega : 16 ≤ k)
               norm_num at ha1 ha2; linarith
             have := z1 (u6 r hf a k i) h2_le8
             rw [h1]; norm_num at this; linarith
           · have h1_le8 : z0 r a k (i - 1) ≤ 8 := by
               by_contra h; have h10 : 10 ≤ z0 r a k (i - 1) := by omega
               rw [hcv, h2] at hpos
               have ha1 := z1 (by omega : 0 < 10) h10
               have ha2 := z1 (by omega : 0 < 16) (by omega : 16 ≤ k)
               norm_num at ha1 ha2; linarith
             have := z1 (u6 r hf a k (i - 1)) h1_le8
             rw [h2]; norm_num at this; linarith
private lemma Y9 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk16 : k = 16 ∨ k = 17)
   (hex : ∃ i0 : ZMod k, y5 r (z5 r a k i0) < 0) :
   0 < k9 r a := by
 have hk0 : 0 < k := by omega
 have : NeZero k := ⟨by omega⟩
 have hk12 : 12 ≤ k := by omega
 have hkinL : inL k = true := by rcases hk16 with rfl | rfl <;> decide
 rw [u9 r a k hka hk0]
 let P : ZMod k → ℚ := fun i =>
   if z0 r a k (i - 1) = 3 ∧ z0 r a k i = 9 then 1 / 140
   else if z0 r a k (i - 1) = 3 ∧ z0 r a k i ≠ 9 then -1 / 150
   else 0
 rw [m8 _ P]
 have hside_9 : ∀ i : ZMod k, z0 r a k (i - 1) = 9 → z0 r a k i = 3 := by
   intro i h9
   rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a k i := by have := hf (z5 r a k i).symm; change 3 ≤ z0 r a k i at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a k i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h9] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     have h2 := z1 (by omega : 0 < 16) (by omega : 16 ≤ k)
     norm_num at h1 h2; linarith
 have hside_9' : ∀ i : ZMod k, z0 r a k i = 9 → z0 r a k (i - 1) = 3 := by
   intro i h9
   rcases z9 r hr hmin hf hmax hk a k hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a k (i - 1) := by have := hf (z5 r a k (i - 1)).symm; change 3 ≤ z0 r a k (i - 1) at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a k i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h9] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     have h2 := z1 (by omega : 0 < 16) (by omega : 16 ≤ k)
     norm_num at h1 h2; linarith
 have hdir_bound := c6 r hr hmin hf hmax hk a k hka hk16 hside_9 hside_9'
 have hstep : ∀ i : ZMod k, 0 ≤ y0 r (z5 r a k i) + P i - P (i + 1) := by
   intro i
   have hd := hdir_bound i
   have hin : 0 ≤ w9 r (z5 r a k i) := v7 r _
   unfold y0
   by_cases h1 : z0 r a k (i - 1) = 9
   · have h2 : z0 r a k i = 3 := hside_9 i h1
     rw [if_pos (Or.inl h1)] at hd
     have hPi : P i = 0 := by simp [P, h1]
     by_cases h3 : z0 r a k (i + 1) = 9
     · have hPi1 : P (i + 1) = 1 / 140 := by simp [P, h2, h3]
       have hab := g9 r hr hmin hf hmax hk a k hka hk12 i 9 (Or.inr (Or.inr (Or.inl rfl))) h1 h2 h3
       unfold z4 at hab; simp at hab
       rw [hPi, hPi1, hab]; norm_num; linarith
     · have hPi1 : P (i + 1) = -1 / 150 := by simp [P, h2, h3]
       rw [hPi, hPi1]; linarith
   · by_cases h2 : z0 r a k i = 9
     · have h1' : z0 r a k (i - 1) = 3 := hside_9' i h2
       rw [if_pos (Or.inr h2)] at hd
       have hPi : P i = 1 / 140 := by simp [P, h1', h2]
       have hPi1 : P (i + 1) = 0 := by simp [P, h2]
       rw [hPi, hPi1]; linarith
     · rw [if_neg (by tauto)] at hd
       by_cases h33 : z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3
       · rw [if_pos h33] at hd
         have hPi : P i = -1 / 150 := by simp [P, h33.1, h33.2]
         have hPi1 : P (i + 1) ≤ 1 / 140 := by simp only [P]; split_ifs <;> norm_num
         rw [hPi]; linarith
       · rw [if_neg h33] at hd
         by_cases hnn : z0 r a k (i - 1) ≠ 3 ∧ z0 r a k i ≠ 3
         · rw [if_pos hnn] at hd
           have hPi : P i = 0 := by simp [P, hnn.1]
           have hPi1 : P (i + 1) = 0 := by simp [P, hnn.2]
           rw [hPi, hPi1]; linarith
         · rw [if_neg hnn] at hd
           by_cases h1_3 : z0 r a k (i - 1) = 3
           · have h2_ne3 : z0 r a k i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
             have hPi : P i = -1 / 150 := by simp [P, h1_3, h2]
             have hPi1 : P (i + 1) = 0 := by simp [P, h2_ne3]
             rw [hPi, hPi1]; linarith
           · have h2_3 : z0 r a k i = 3 := by tauto
             have hPi : P i = 0 := by simp [P, h1_3]
             have hPi1 : P (i + 1) ≤ 1 / 140 := by simp only [P]; split_ifs <;> norm_num
             rw [hPi]; linarith
 obtain ⟨i0, hi0⟩ := hex
 have hi0_pos : 0 < y0 r (z5 r a k i0) + P i0 - P (i0 + 1) := by
   have hd := hdir_bound i0
   have h9 : z0 r a k (i0 - 1) = 9 ∨ z0 r a k i0 = 9 := by
     by_contra hno9
     rw [if_neg hno9] at hd
     split_ifs at hd <;> linarith
   have hin : 0 ≤ w9 r (z5 r a k i0) := v7 r _
   unfold y0
   rw [if_pos h9] at hd
   rcases h9 with h1 | h2
   · have h2 : z0 r a k i0 = 3 := hside_9 i0 h1
     have hPi : P i0 = 0 := by simp [P, h1]
     by_cases h3 : z0 r a k (i0 + 1) = 9
     · have hPi1 : P (i0 + 1) = 1 / 140 := by simp [P, h2, h3]
       have hab := g9 r hr hmin hf hmax hk a k hka hk12 i0 9 (Or.inr (Or.inr (Or.inl rfl))) h1 h2 h3
       unfold z4 at hab; simp at hab
       rw [hPi, hPi1, hab]; norm_num; linarith
     · have hPi1 : P (i0 + 1) = -1 / 150 := by simp [P, h2, h3]
       rw [hPi, hPi1]; linarith
   · have h1' : z0 r a k (i0 - 1) = 3 := hside_9' i0 h2
     have hPi : P i0 = 1 / 140 := by simp [P, h1', h2]
     have hPi1 : P (i0 + 1) = 0 := by simp [P, h2]
     rw [hPi, hPi1]; linarith
 exact Finset.sum_pos' (fun i _ => hstep i) ⟨i0, mem_univ _, hi0_pos⟩
private lemma b9 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (hka : Fz r a = 14) :
   0 < k9 r a := by
 have hk12 : 12 ≤ 14 := by omega
 have hkinL : inL 14 = true := by decide
 rw [u9 r a 14 hka (by omega)]
 let P : ZMod 14 → ℚ := fun i =>
   if z0 r a 14 (i - 1) = 3 ∧ z0 r a 14 i = 10 then 1 / 180
   else if z0 r a 14 (i - 1) = 3 ∧ z0 r a 14 i ≠ 10 then -1 / 180
   else 0
 rw [m8 _ P]
 have hside_10 : ∀ i : ZMod 14, z0 r a 14 (i - 1) = 10 → z0 r a 14 i = 3 := by
   intro i h10
   rcases z9 r hr hmin hf hmax hk a 14 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a 14 i := by have := hf (z5 r a 14 i).symm; change 3 ≤ z0 r a 14 i at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a 14 i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h10] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     norm_num at h1; linarith
 have hside_10' : ∀ i : ZMod 14, z0 r a 14 i = 10 → z0 r a 14 (i - 1) = 3 := by
   intro i h10
   rcases z9 r hr hmin hf hmax hk a 14 hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a 14 (i - 1) := by have := hf (z5 r a 14 (i - 1)).symm; change 3 ≤ z0 r a 14 (i - 1) at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a 14 i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h10] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     norm_num at h1; linarith
 have hdir_bound : ∀ i : ZMod 14,
     (if z0 r a 14 (i - 1) = 10 ∨ z0 r a 14 i = 10 then -1 / 210
      else if z0 r a 14 (i - 1) = 3 ∧ z0 r a 14 i = 3 then 13 / 210
      else if z0 r a 14 (i - 1) ≠ 3 ∧ z0 r a 14 i ≠ 3 then 1 / 84
      else 2 / 315) ≤ y5 r (z5 r a 14 i) := by
   intro i
   unfold y5; rw [w0 hka i]
   set L := k8 r (z5 r a 14 i).fst
   have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a 14 i).fst
   have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
     rw [v6]; have := hmin (z5 r a 14 i).fst; have := k7 r hf hk (z5 r a 14 i).fst; omega
   have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
     obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
   have hpos : 0 < z4 L := by rw [← z8]; exact hk _
   have hmem : 14 ∈ L := (v4 r _ 14).mpr ⟨z5 r a 14 i, rfl, w0 hka i⟩
   rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
     ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
   · omega
   · omega
   · rw [hdv]
     have hne33 : ¬ (z0 r a 14 (i - 1) = 3 ∧ z0 r a 14 i = 3) := by
       rintro ⟨h1, h2⟩
       rcases z9 r hr hmin hf hmax hk a 14 hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
       · change L = _ at hfv; rw [h35] at hfv; simp at hfv
       · change L.Perm _ at hp; rw [h1, h2, h35] at hp; have hc := hp.count_eq (a := 5); simp at hc
     split_ifs <;> norm_num
   · rw [hdv]
     rcases z9 r hr hmin hf hmax hk a 14 hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
     · change L = _ at hfv; rw [hfv]; unfold z4; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; norm_num
     · change z4 L = _ at hcv; rw [hcv]
       by_cases h10 : z0 r a 14 (i - 1) = 10 ∨ z0 r a 14 i = 10
       · rw [if_pos h10]
         rcases h10 with h10l | h10r
         · rw [h10l, hside_10 i h10l]; norm_num
         · rw [h10r, hside_10' i h10r]; norm_num
       · rw [if_neg h10]
         have h1ne : z0 r a 14 (i - 1) ≠ 10 := fun h => h10 (Or.inl h)
         have h2ne : z0 r a 14 i ≠ 10 := fun h => h10 (Or.inr h)
         by_cases h33 : z0 r a 14 (i - 1) = 3 ∧ z0 r a 14 i = 3
         · rw [if_pos h33, h33.1, h33.2]; norm_num
         · rw [if_neg h33]
           by_cases hnn : z0 r a 14 (i - 1) ≠ 3 ∧ z0 r a 14 i ≠ 3
           · rw [if_pos hnn]
             have hs1_3 : 3 ≤ z0 r a 14 (i - 1) := hf _; have hs2_3 : 3 ≤ z0 r a 14 i := hf _
             have hle4 : z0 r a 14 (i - 1) ≤ 4 ∨ z0 r a 14 i ≤ 4 := by
               by_contra h; push Not at h
               rw [hcv] at hpos
               have ha1 := z1 (by omega : 0 < 5) (by omega : 5 ≤ z0 r a 14 (i - 1))
               have ha2 := z1 (by omega : 0 < 5) (by omega : 5 ≤ z0 r a 14 i)
               norm_num at ha1 ha2; linarith
             rcases hle4 with h1 | h2
             · have h1_4 : z0 r a 14 (i - 1) = 4 := by omega
               have h2_le5 : z0 r a 14 i ≤ 5 := by
                 by_contra h; have h6 : 6 ≤ z0 r a 14 i := by omega
                 rw [hcv, h1_4] at hpos
                 have ha2 := z1 (by omega : 0 < 6) h6; norm_num at ha2; linarith
               have := z1 (u6 r hf a 14 i) h2_le5
               rw [h1_4]; norm_num at this; linarith
             · have h2_4 : z0 r a 14 i = 4 := by omega
               have h1_le5 : z0 r a 14 (i - 1) ≤ 5 := by
                 by_contra h; have h6 : 6 ≤ z0 r a 14 (i - 1) := by omega
                 rw [hcv, h2_4] at hpos
                 have ha1 := z1 (by omega : 0 < 6) h6; norm_num at ha1; linarith
               have := z1 (u6 r hf a 14 (i - 1)) h1_le5
               rw [h2_4]; norm_num at this; linarith
           · rw [if_neg hnn]
             have h3_or : z0 r a 14 (i - 1) = 3 ∨ z0 r a 14 i = 3 := by tauto
             rcases h3_or with h1 | h2
             · have h2_le9 : z0 r a 14 i ≤ 9 := by
                 by_contra h; have h11 : 11 ≤ z0 r a 14 i := by omega
                 rw [hcv, h1] at hpos
                 have ha1 := z1 (by omega : 0 < 11) h11; norm_num at ha1; linarith
               have := z1 (u6 r hf a 14 i) h2_le9
               rw [h1]; norm_num at this; linarith
             · have h1_le9 : z0 r a 14 (i - 1) ≤ 9 := by
                 by_contra h; have h11 : 11 ≤ z0 r a 14 (i - 1) := by omega
                 rw [hcv, h2] at hpos
                 have ha1 := z1 (by omega : 0 < 11) h11; norm_num at ha1; linarith
               have := z1 (u6 r hf a 14 (i - 1)) h1_le9
               rw [h2]; norm_num at this; linarith
 have hstep : ∀ i : ZMod 14, 0 < y0 r (z5 r a 14 i) + P i - P (i + 1) := by
   intro i
   have hd := hdir_bound i
   have hin : 0 ≤ w9 r (z5 r a 14 i) := v7 r _
   unfold y0
   by_cases h1 : z0 r a 14 (i - 1) = 10
   · have h2 : z0 r a 14 i = 3 := hside_10 i h1
     rw [if_pos (Or.inl h1)] at hd
     have hPi : P i = 0 := by simp [P, h1]
     by_cases h3 : z0 r a 14 (i + 1) = 10
     · have hPi1 : P (i + 1) = 1 / 180 := by simp [P, h2, h3]
       have hab := g9 r hr hmin hf hmax hk a 14 hka hk12 i 10 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h1 h2 h3
       unfold z4 at hab; simp at hab
       rw [hPi, hPi1, hab]; norm_num; linarith
     · have hPi1 : P (i + 1) = -1 / 180 := by simp [P, h2, h3]
       rw [hPi, hPi1]; linarith
   · by_cases h2 : z0 r a 14 i = 10
     · have h1' : z0 r a 14 (i - 1) = 3 := hside_10' i h2
       rw [if_pos (Or.inr h2)] at hd
       have hPi : P i = 1 / 180 := by simp [P, h1', h2]
       have hPi1 : P (i + 1) = 0 := by simp [P, h2]
       rw [hPi, hPi1]; linarith
     · rw [if_neg (by tauto)] at hd
       by_cases h33 : z0 r a 14 (i - 1) = 3 ∧ z0 r a 14 i = 3
       · rw [if_pos h33] at hd
         have hPi : P i = -1 / 180 := by simp [P, h33.1, h33.2]
         have hPi1 : P (i + 1) ≤ 1 / 180 := by simp only [P]; split_ifs <;> norm_num
         rw [hPi]; linarith
       · rw [if_neg h33] at hd
         by_cases hnn : z0 r a 14 (i - 1) ≠ 3 ∧ z0 r a 14 i ≠ 3
         · rw [if_pos hnn] at hd
           have hPi : P i = 0 := by simp [P, hnn.1]
           have hPi1 : P (i + 1) = 0 := by simp [P, hnn.2]
           rw [hPi, hPi1]; linarith
         · rw [if_neg hnn] at hd
           by_cases h1_3 : z0 r a 14 (i - 1) = 3
           · have h2_ne3 : z0 r a 14 i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
             have hPi : P i = -1 / 180 := by simp [P, h1_3, h2]
             have hPi1 : P (i + 1) = 0 := by simp [P, h2_ne3]
             rw [hPi, hPi1]; linarith
           · have h2_3 : z0 r a 14 i = 3 := by tauto
             have hPi : P i = 0 := by simp [P, h1_3]
             have hPi1 : P (i + 1) ≤ 1 / 180 := by simp only [P]; split_ifs <;> norm_num
             rw [hPi]; linarith
 exact Finset.sum_pos (fun i _ => hstep i) Finset.univ_nonempty
private lemma b4 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (hka : Fz r a = 12) :
   0 < k9 r a := by
 have hk12 : 12 ≤ 12 := le_rfl
 have hkinL : inL 12 = true := by decide
 rw [u9 r a 12 hka (by omega)]
 let P : ZMod 12 → ℚ := fun i =>
   if z0 r a 12 (i - 1) = 3 ∧ z0 r a 12 i = 11 then 1 / 400
   else if z0 r a 12 (i - 1) = 3 ∧ z0 r a 12 i ≠ 11 then -1 / 400
   else 0
 rw [m8 _ P]
 have hside_11 : ∀ i : ZMod 12, z0 r a 12 (i - 1) = 11 → z0 r a 12 i = 3 := by
   intro i h11
   rcases z9 r hr hmin hf hmax hk a 12 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a 12 i := by have := hf (z5 r a 12 i).symm; change 3 ≤ z0 r a 12 i at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a 12 i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h11] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     norm_num at h1; linarith
 have hside_11' : ∀ i : ZMod 12, z0 r a 12 i = 11 → z0 r a 12 (i - 1) = 3 := by
   intro i h11
   rcases z9 r hr hmin hf hmax hk a 12 hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a 12 (i - 1) := by have := hf (z5 r a 12 (i - 1)).symm; change 3 ≤ z0 r a 12 (i - 1) at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a 12 i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h11] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4
     norm_num at h1; linarith
 have hdir_bound : ∀ i : ZMod 12,
     (if z0 r a 12 (i - 1) = 11 ∨ z0 r a 12 i = 11 then -3 / 1540
      else if z0 r a 12 (i - 1) = 3 ∧ z0 r a 12 i = 3 then 31 / 420
      else if z0 r a 12 (i - 1) ≠ 3 ∧ z0 r a 12 i ≠ 3 then 1 / 42
      else 1 / 140) ≤ y5 r (z5 r a 12 i) := by
   intro i
   unfold y5; rw [w0 hka i]
   set L := k8 r (z5 r a 12 i).fst
   have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a 12 i).fst
   have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
     rw [v6]; have := hmin (z5 r a 12 i).fst; have := k7 r hf hk (z5 r a 12 i).fst; omega
   have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
     obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
   have hpos : 0 < z4 L := by rw [← z8]; exact hk _
   have hmem : 12 ∈ L := (v4 r _ 12).mpr ⟨z5 r a 12 i, rfl, w0 hka i⟩
   rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
     ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
   · omega
   · omega
   · rw [hdv]
     have hne33 : ¬ (z0 r a 12 (i - 1) = 3 ∧ z0 r a 12 i = 3) := by
       rintro ⟨h1, h2⟩
       rcases z9 r hr hmin hf hmax hk a 12 hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
       · change L = _ at hfv; rw [h35] at hfv; simp at hfv
       · change L.Perm _ at hp; rw [h1, h2, h35] at hp; have hc := hp.count_eq (a := 5); simp at hc
     split_ifs <;> norm_num
   · rw [hdv]
     rcases z9 r hr hmin hf hmax hk a 12 hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
     · change L = _ at hfv; rw [hfv]; unfold z4; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; norm_num
     · change z4 L = _ at hcv; rw [hcv]
       by_cases h11 : z0 r a 12 (i - 1) = 11 ∨ z0 r a 12 i = 11
       · rw [if_pos h11]
         rcases h11 with h11l | h11r
         · rw [h11l, hside_11 i h11l]; norm_num
         · rw [h11r, hside_11' i h11r]; norm_num
       · rw [if_neg h11]
         have h1ne : z0 r a 12 (i - 1) ≠ 11 := fun h => h11 (Or.inl h)
         have h2ne : z0 r a 12 i ≠ 11 := fun h => h11 (Or.inr h)
         by_cases h33 : z0 r a 12 (i - 1) = 3 ∧ z0 r a 12 i = 3
         · rw [if_pos h33, h33.1, h33.2]; norm_num
         · rw [if_neg h33]
           by_cases hnn : z0 r a 12 (i - 1) ≠ 3 ∧ z0 r a 12 i ≠ 3
           · rw [if_pos hnn]
             have hs1_3 : 3 ≤ z0 r a 12 (i - 1) := hf _; have hs2_3 : 3 ≤ z0 r a 12 i := hf _
             have hle4 : z0 r a 12 (i - 1) ≤ 4 ∨ z0 r a 12 i ≤ 4 := by
               by_contra h; push Not at h
               rw [hcv] at hpos
               have ha1 := z1 (by omega : 0 < 5) (by omega : 5 ≤ z0 r a 12 (i - 1))
               have ha2 := z1 (by omega : 0 < 5) (by omega : 5 ≤ z0 r a 12 i)
               norm_num at ha1 ha2; linarith
             rcases hle4 with h1 | h2
             · have h1_4 : z0 r a 12 (i - 1) = 4 := by omega
               have h2_le5 : z0 r a 12 i ≤ 5 := by
                 by_contra h; have h6 : 6 ≤ z0 r a 12 i := by omega
                 rw [hcv, h1_4] at hpos
                 have ha2 := z1 (by omega : 0 < 6) h6; norm_num at ha2; linarith
               have := z1 (u6 r hf a 12 i) h2_le5
               rw [h1_4]; norm_num at this; linarith
             · have h2_4 : z0 r a 12 i = 4 := by omega
               have h1_le5 : z0 r a 12 (i - 1) ≤ 5 := by
                 by_contra h; have h6 : 6 ≤ z0 r a 12 (i - 1) := by omega
                 rw [hcv, h2_4] at hpos
                 have ha1 := z1 (by omega : 0 < 6) h6; norm_num at ha1; linarith
               have := z1 (u6 r hf a 12 (i - 1)) h1_le5
               rw [h2_4]; norm_num at this; linarith
           · rw [if_neg hnn]
             have h3_or : z0 r a 12 (i - 1) = 3 ∨ z0 r a 12 i = 3 := by tauto
             rcases h3_or with h1 | h2
             · have h2_le10 : z0 r a 12 i ≤ 10 := by
                 by_contra h; have h12' : 12 ≤ z0 r a 12 i := by omega
                 rw [hcv, h1] at hpos
                 have ha1 := z1 (by omega : 0 < 12) h12'; norm_num at ha1; linarith
               have := z1 (u6 r hf a 12 i) h2_le10
               rw [h1]; norm_num at this; linarith
             · have h1_le10 : z0 r a 12 (i - 1) ≤ 10 := by
                 by_contra h; have h12' : 12 ≤ z0 r a 12 (i - 1) := by omega
                 rw [hcv, h2] at hpos
                 have ha1 := z1 (by omega : 0 < 12) h12'; norm_num at ha1; linarith
               have := z1 (u6 r hf a 12 (i - 1)) h1_le10
               rw [h2]; norm_num at this; linarith
 have hstep : ∀ i : ZMod 12, 0 < y0 r (z5 r a 12 i) + P i - P (i + 1) := by
   intro i
   have hd := hdir_bound i
   have hin : 0 ≤ w9 r (z5 r a 12 i) := v7 r _
   unfold y0
   by_cases h1 : z0 r a 12 (i - 1) = 11
   · have h2 : z0 r a 12 i = 3 := hside_11 i h1
     rw [if_pos (Or.inl h1)] at hd
     have hPi : P i = 0 := by simp [P, h1]
     by_cases h3 : z0 r a 12 (i + 1) = 11
     · have hPi1 : P (i + 1) = 1 / 400 := by simp [P, h2, h3]
       have hab := g9 r hr hmin hf hmax hk a 12 hka hk12 i 11 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h1 h2 h3
       unfold z4 at hab; simp at hab
       rw [hPi, hPi1, hab]; norm_num; linarith
     · have hPi1 : P (i + 1) = -1 / 400 := by simp [P, h2, h3]
       rw [hPi, hPi1]; linarith
   · by_cases h2 : z0 r a 12 i = 11
     · have h1' : z0 r a 12 (i - 1) = 3 := hside_11' i h2
       rw [if_pos (Or.inr h2)] at hd
       have hPi : P i = 1 / 400 := by simp [P, h1', h2]
       have hPi1 : P (i + 1) = 0 := by simp [P, h2]
       rw [hPi, hPi1]; linarith
     · rw [if_neg (by tauto)] at hd
       by_cases h33 : z0 r a 12 (i - 1) = 3 ∧ z0 r a 12 i = 3
       · rw [if_pos h33] at hd
         have hPi : P i = -1 / 400 := by simp [P, h33.1, h33.2]
         have hPi1 : P (i + 1) ≤ 1 / 400 := by simp only [P]; split_ifs <;> norm_num
         rw [hPi]; linarith
       · rw [if_neg h33] at hd
         by_cases hnn : z0 r a 12 (i - 1) ≠ 3 ∧ z0 r a 12 i ≠ 3
         · rw [if_pos hnn] at hd
           have hPi : P i = 0 := by simp [P, hnn.1]
           have hPi1 : P (i + 1) = 0 := by simp [P, hnn.2]
           rw [hPi, hPi1]; linarith
         · rw [if_neg hnn] at hd
           by_cases h1_3 : z0 r a 12 (i - 1) = 3
           · have h2_ne3 : z0 r a 12 i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
             have hPi : P i = -1 / 400 := by simp [P, h1_3, h2]
             have hPi1 : P (i + 1) = 0 := by simp [P, h2_ne3]
             rw [hPi, hPi1]; linarith
           · have h2_3 : z0 r a 12 i = 3 := by tauto
             have hPi : P i = 0 := by simp [P, h1_3]
             have hPi1 : P (i + 1) ≤ 1 / 400 := by simp only [P]; split_ifs <;> norm_num
             rw [hPi]; linarith
 exact Finset.sum_pos (fun i _ => hstep i) Finset.univ_nonempty
private lemma a4 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (hka : Fz r a = 13)
   (i : ZMod 13)
   (hprev : z0 r a 13 (i - 1) = 10) (hcurr : z0 r a 13 i = 3)
   (hnext : z0 r a 13 (i + 1) = 11) :
   w9 r (z5 r a 13 i) = 17 / 1155 := by
 have hk12 : 12 ≤ 13 := by omega
 have hdeg_i : Nat.card (G.neighborSet (z5 r a 13 i).fst) = 3 := by
   rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨h3, _, _⟩
   · omega
   · exact h3
 have hdeg_i1 : Nat.card (G.neighborSet (z5 r a 13 (i + 1)).fst) = 3 := by
   rcases z9 r hr hmin hf hmax hk a 13 hka hk12 (i + 1) with ⟨_, _, h3, _⟩ | ⟨h3, _, _⟩
   · omega
   · exact h3
 have h3e : Fz r (z5 r a 13 i).symm = 3 := hcurr
 have hap := j5 r (z5 r a 13 i) h3e
 set d := (Fp r) ((Fp r) (z5 r a 13 i).symm)
 have hi_sides := v9 r a 13 hka (by omega) i
 have hi1_sides := v9 r a 13 hka (by omega) (i + 1)
 have hper_i : r (r (r (z5 r a 13 i))) = z5 r a 13 i := (w3 r hr _ hdeg_i).1
 have hr2_i : r (r (z5 r a 13 i)) = r.symm (z5 r a 13 i) := (Equiv.eq_symm_apply r).mpr hper_i
 have hper_i1 : r (r (r (z5 r a 13 (i + 1)))) = z5 r a 13 (i + 1) := (w3 r hr _ hdeg_i1).1
 have hrs2_i1 : r.symm (r.symm (z5 r a 13 (i + 1))) = r (z5 r a 13 (i + 1)) := by
   apply r.injective; apply r.injective
   rw [apply_symm_apply, apply_symm_apply]; exact hper_i1.symm
 have hfs_l : Fz r (r.symm d) = 10 := by rw [hap.2.2.2.1, hr2_i, hi_sides.2.2, hprev]
 have hfs_r : Fz r (r d) = 11 := by rw [hap.2.2.2.2, m0 hka (by omega) i, hrs2_i1, hi1_sides.2.1, hnext]
 have hfvec_d : k8 r d.fst = [3, 10, 11] := by
   have hpos : 0 < z4 (k8 r d.fst) := by rw [← z8]; exact hk d.fst
   rcases v5 r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
   · rw [hap.1, hfs_r, hfs_l] at hp
     exact z3 (k3 r d.fst) (by decide) (hp.trans u4.2.2.2.1)
   · exfalso; rw [hap.1, hfs_r, hfs_l] at hp; rw [y9 hp] at hpos
     unfold z4 at hpos; simp at hpos
     have := z1 (by omega : 0 < 3) (hf (r (r d))); norm_num at this; linarith
   · exfalso; rw [hap.1, hfs_r, hfs_l] at hp; rw [y9 hp] at hpos
     unfold z4 at hpos; simp at hpos
     have h1 := z1 (by omega : 0 < 3) (hf (r (r d)))
     have h2 := z1 (by omega : 0 < 3) (hf (r (r (r d)))); norm_num at h1 h2; linarith
 unfold w9 m6
 rw [if_pos h3e]
 change q8 (k8 r d.fst) (Fz r d) * (z4 (k8 r d.fst) - 1 / 105) = _
 rw [hfvec_d, hap.1]; unfold q8 z4; norm_num
private lemma V4 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11])
   (a : G.Dart) (hka : Fz r a = 13)
   (i : ZMod 13)
   (hcurr : z0 r a 13 i = 3)
   (hcase : (z0 r a 13 (i - 1) = 11 ∧ z0 r a 13 (i + 1) = 3) ∨
            (z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 (i + 1) = 11)) :
   47 / 3465 ≤ w9 r (z5 r a 13 i) := by
 have hk12 : 12 ≤ 13 := by omega
 have h3e : Fz r (z5 r a 13 i).symm = 3 := hcurr
 have hap := j5 r (z5 r a 13 i) h3e
 set d := (Fp r) ((Fp r) (z5 r a 13 i).symm)
 have hi_sides := v9 r a 13 hka (by omega) i
 have hi1_sides := v9 r a 13 hka (by omega) (i + 1)
 have hlr : (Fz r (r.symm d) = 11 ∧ Fz r (r d) = 3) ∨
     (Fz r (r.symm d) = 3 ∧ Fz r (r d) = 11) := by
   rcases hcase with ⟨h11, h3⟩ | ⟨h3, h11⟩
   · left; constructor
     · have hdeg : Nat.card (G.neighborSet (z5 r a 13 i).fst) = 3 := by
         rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h, _, _⟩ | ⟨h, _, _⟩
         · omega
         · exact h
       have hper := (w3 r hr _ hdeg).1
       have hr2 : r (r (z5 r a 13 i)) = r.symm (z5 r a 13 i) := (Equiv.eq_symm_apply r).mpr hper
       rw [hap.2.2.2.1, hr2, hi_sides.2.2, h11]
     · rw [hap.2.2.2.2, m0 hka (by omega) i]
       rcases z9 r hr hmin hf hmax hk a 13 hka hk12 (i + 1) with ⟨h4, _, _, hfv⟩ | ⟨h3d, _, _⟩
       · have hper := (u1 r hr _ h4).1
         have hrs2 : r.symm (r.symm (z5 r a 13 (i + 1))) = r (r (z5 r a 13 (i + 1))) := by
           apply r.injective; apply r.injective
           rw [apply_symm_apply, apply_symm_apply]; exact hper.symm
         rw [hrs2]
         have hp4 := Z8 r hr (z5 r a 13 (i + 1)) h4
         rw [hfv, hi1_sides.1] at hp4
         have hm : Fz r (r (r (z5 r a 13 (i + 1)))) ∈ ([3, 3, 3, 13] : List ℕ) :=
           hp4.mem_iff.mpr (by simp)
         have hne13 : Fz r (r (r (z5 r a 13 (i + 1)))) ≠ 13 := by
           intro he
           have hc2 : 2 ≤ ([13, Fz r (r (z5 r a 13 (i + 1))),
               Fz r (r (r (z5 r a 13 (i + 1)))),
               Fz r (r.symm (z5 r a 13 (i + 1)))] : List ℕ).count 13 := by
             rw [he]; simp
           rw [← hp4.count_eq] at hc2; simp at hc2
         simp only [mem_cons, not_mem_nil, or_false] at hm
         rcases hm with h | h | h | h <;> omega
       · have hper := (w3 r hr _ h3d).1
         have hrs2 : r.symm (r.symm (z5 r a 13 (i + 1))) = r (z5 r a 13 (i + 1)) := by
           apply r.injective; apply r.injective
           rw [apply_symm_apply, apply_symm_apply]; exact hper.symm
         rw [hrs2, hi1_sides.2.1, h3]
   · right; constructor
     · rw [hap.2.2.2.1]
       rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨h4, _, _, hfv⟩ | ⟨h3d, _, _⟩
       · have hp4 := Z8 r hr (z5 r a 13 i) h4
         rw [hfv, hi_sides.1] at hp4
         have hm : Fz r (r (r (z5 r a 13 i))) ∈ ([3, 3, 3, 13] : List ℕ) := hp4.mem_iff.mpr (by simp)
         have hne13 : Fz r (r (r (z5 r a 13 i))) ≠ 13 := by
           intro he
           have hc2 : 2 ≤ ([13, Fz r (r (z5 r a 13 i)),
               Fz r (r (r (z5 r a 13 i))),
               Fz r (r.symm (z5 r a 13 i))] : List ℕ).count 13 := by
             rw [he]; simp
           rw [← hp4.count_eq] at hc2; simp at hc2
         simp only [mem_cons, not_mem_nil, or_false] at hm
         rcases hm with h | h | h | h <;> omega
       · have hper := (w3 r hr _ h3d).1
         have hr2 : r (r (z5 r a 13 i)) = r.symm (z5 r a 13 i) := (Equiv.eq_symm_apply r).mpr hper
         rw [hr2, hi_sides.2.2, h3]
     · have hdeg : Nat.card (G.neighborSet (z5 r a 13 (i + 1)).fst) = 3 := by
         rcases z9 r hr hmin hf hmax hk a 13 hka hk12 (i + 1) with ⟨_, _, h, _⟩ | ⟨h, _, _⟩
         · omega
         · exact h
       have hper := (w3 r hr _ hdeg).1
       have hrs2 : r.symm (r.symm (z5 r a 13 (i + 1))) = r (z5 r a 13 (i + 1)) := by
         apply r.injective; apply r.injective
         rw [apply_symm_apply, apply_symm_apply]; exact hper.symm
       rw [hap.2.2.2.2, m0 hka (by omega) i, hrs2, hi1_sides.2.1, h11]
 have hfvec_d : k8 r d.fst = [3, 3, 11] ∨ k8 r d.fst = [3, 3, 3, 11] := by
   have hpos : 0 < z4 (k8 r d.fst) := by rw [← z8]; exact hk d.fst
   rcases v5 r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
   · left; rw [hap.1] at hp
     rcases hlr with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
     · rw [hl, hr'] at hp; exact z3 (k3 r d.fst) (by decide) hp
     · rw [hl, hr'] at hp; exact z3 (k3 r d.fst) (by decide) (hp.trans u4.2.2.2.1)
   · right; rw [hap.1] at hp
     set x := Fz r (r (r d))
     have hx3 : 3 ≤ x := hf _
     have hcv : z4 (k8 r d.fst) = -1 + 2 / 3 + (11 : ℚ)⁻¹ + (x : ℚ)⁻¹ := by
       rw [y9 hp]; unfold z4
       rcases hlr with ⟨hl, hr'⟩ | ⟨hl, hr'⟩ <;> (rw [hl, hr']; simp; ring)
     rw [hcv] at hpos
     have hx_le4 : x ≤ 4 := by
       by_contra h; have h5 : 5 ≤ x := by omega
       have := z1 (by omega : 0 < 5) h5; norm_num at this; linarith
     have hp4 : (k8 r d.fst).Perm [3, 3, x, 11] := by
       rcases hlr with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
       · rw [hl, hr'] at hp; exact hp
       · rw [hl, hr'] at hp
         exact hp.trans ((List.Perm.cons 3 (List.Perm.swap x 11 [3])).trans
           ((List.Perm.cons 3 (List.Perm.cons x (List.Perm.swap 3 11 []))).trans
             (List.Perm.cons 3 (List.Perm.swap 3 x [11]))))
     have hx_ne4 : x ≠ 4 := by
       intro hx4; rw [hx4] at hp4
       exact hno11 d.fst (z3 (k3 r d.fst) (by decide) hp4)
     have hx_eq3 : x = 3 := by omega
     rw [hx_eq3] at hp4
     exact z3 (k3 r d.fst) (by decide) hp4
   · exfalso; rw [hap.1] at hp; rw [y9 hp] at hpos; unfold z4 at hpos
     have h1 := z1 (by omega : 0 < 3) (hf (r (r d)))
     have h2 := z1 (by omega : 0 < 3) (hf (r (r (r d))))
     rcases hlr with ⟨hl, hr'⟩ | ⟨hl, hr'⟩ <;> (rw [hl, hr'] at hpos; simp at hpos; norm_num at h1 h2; linarith)
 unfold w9 m6
 rw [if_pos h3e]
 change 47 / 3465 ≤ q8 (k8 r d.fst) (Fz r d) * (z4 (k8 r d.fst) - 1 / 105)
 rw [hap.1]
 rcases hfvec_d with h | h <;> (rw [h]; unfold q8 z4; norm_num)
private lemma i4 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (hka : Fz r a = 13)
   (hside_11 : ∀ i : ZMod 13, z0 r a 13 (i - 1) = 11 → z0 r a 13 i = 3)
   (hside_11' : ∀ i : ZMod 13, z0 r a 13 i = 11 → z0 r a 13 (i - 1) = 3)
   (hnn_le5 : ∀ i : ZMod 13, z0 r a 13 (i - 1) ≠ 3 → z0 r a 13 i ≠ 3 →
     z0 r a 13 (i - 1) ≤ 5 ∧ z0 r a 13 i ≤ 5)
   (i : ZMod 13) :
   (if z0 r a 13 (i - 1) = 11 ∨ z0 r a 13 i = 11 then -251 / 30030
    else if z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 i = 3 then 92 / 1365
    else if z0 r a 13 (i - 1) ≠ 3 ∧ z0 r a 13 i ≠ 3 then 19 / 1092
    else if (z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 i ≤ 5) ∨
            (z0 r a 13 i = 3 ∧ z0 r a 13 (i - 1) ≤ 5) then 55 / 1092
    else if z0 r a 13 (i - 1) ≤ 9 ∧ z0 r a 13 i ≤ 9 then 97 / 8190
    else 1 / 1365) ≤ y5 r (z5 r a 13 i) := by
 have hk12 : 12 ≤ 13 := by omega
 have hkinL : inL 13 = true := by decide
 unfold y5; rw [w0 hka i]
 set L := k8 r (z5 r a 13 i).fst
 have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a 13 i).fst
 have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
   rw [v6]; have := hmin (z5 r a 13 i).fst; have := k7 r hf hk (z5 r a 13 i).fst; omega
 have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
   obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
 have hpos : 0 < z4 L := by rw [← z8]; exact hk _
 have hmem : 13 ∈ L := (v4 r _ 13).mpr ⟨z5 r a 13 i, rfl, w0 hka i⟩
 rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
   ⟨_, h17, _⟩ | ⟨_, h19, _⟩ | ⟨h35, hdv⟩ | hdv
 · omega
 · omega
 · rw [hdv]
   have hne33 : ¬ (z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 i = 3) := by
     rintro ⟨h1, h2⟩
     rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
     · change L = _ at hfv; rw [h35] at hfv; simp at hfv
     · change L.Perm _ at hp; rw [h1, h2, h35] at hp; have hc := hp.count_eq (a := 5); simp at hc
   split_ifs <;> norm_num
 · rw [hdv]
   rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, _, hcv⟩
   · change L = _ at hfv; rw [hfv]; unfold z4; simp; rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩]; norm_num
   · change z4 L = _ at hcv; rw [hcv]
     by_cases h11 : z0 r a 13 (i - 1) = 11 ∨ z0 r a 13 i = 11
     · rw [if_pos h11]
       rcases h11 with h11l | h11r
       · rw [h11l, hside_11 i h11l]; norm_num
       · rw [h11r, hside_11' i h11r]; norm_num
     · rw [if_neg h11]
       have h1ne : z0 r a 13 (i - 1) ≠ 11 := fun h => h11 (Or.inl h)
       have h2ne : z0 r a 13 i ≠ 11 := fun h => h11 (Or.inr h)
       by_cases h33 : z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 i = 3
       · rw [if_pos h33, h33.1, h33.2]; norm_num
       · rw [if_neg h33]
         by_cases hnn : z0 r a 13 (i - 1) ≠ 3 ∧ z0 r a 13 i ≠ 3
         · rw [if_pos hnn]
           obtain ⟨h1_5, h2_5⟩ := hnn_le5 i hnn.1 hnn.2
           have hs1_3 : 3 ≤ z0 r a 13 (i - 1) := hf _; have hs2_3 : 3 ≤ z0 r a 13 i := hf _
           have h4 : z0 r a 13 (i - 1) = 4 ∨ z0 r a 13 i = 4 := by
             by_contra h; push Not at h
             have h15 : z0 r a 13 (i - 1) = 5 := by omega
             have h25 : z0 r a 13 i = 5 := by omega
             rw [hcv, h15, h25] at hpos; norm_num at hpos
           rcases h4 with h14 | h24
           · have := z1 (u6 r hf a 13 i) h2_5; rw [h14]; norm_num at this; linarith
           · have := z1 (u6 r hf a 13 (i - 1)) h1_5; rw [h24]; norm_num at this; linarith
         · rw [if_neg hnn]
           by_cases hle5 : (z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 i ≤ 5) ∨ (z0 r a 13 i = 3 ∧ z0 r a 13 (i - 1) ≤ 5)
           · rw [if_pos hle5]
             rcases hle5 with ⟨h1, h2⟩ | ⟨h2, h1⟩
             · have := z1 (u6 r hf a 13 i) h2; rw [h1]; norm_num at this; linarith
             · have := z1 (u6 r hf a 13 (i - 1)) h1; rw [h2]; norm_num at this; linarith
           · rw [if_neg hle5]
             by_cases hle9 : z0 r a 13 (i - 1) ≤ 9 ∧ z0 r a 13 i ≤ 9
             · rw [if_pos hle9]
               have h3_or : z0 r a 13 (i - 1) = 3 ∨ z0 r a 13 i = 3 := by tauto
               rcases h3_or with h1 | h2
               · have := z1 (u6 r hf a 13 i) hle9.2; rw [h1]; norm_num at this; linarith
               · have := z1 (u6 r hf a 13 (i - 1)) hle9.1; rw [h2]; norm_num at this; linarith
             · rw [if_neg hle9]
               have h3_or : z0 r a 13 (i - 1) = 3 ∨ z0 r a 13 i = 3 := by
                 by_contra hc; push Not at hc; exact hnn hc
               rcases h3_or with h1 | h2
               · have h2_le10 : z0 r a 13 i ≤ 10 := by
                   by_contra h; have h12' : 12 ≤ z0 r a 13 i := by omega
                   rw [hcv, h1] at hpos
                   have ha := z1 (by omega : 0 < 12) h12'; norm_num at ha; linarith
                 have := z1 (u6 r hf a 13 i) h2_le10; rw [h1]; norm_num at this; linarith
               · have h1_le10 : z0 r a 13 (i - 1) ≤ 10 := by
                   by_contra h; have h12' : 12 ≤ z0 r a 13 (i - 1) := by omega
                   rw [hcv, h2] at hpos
                   have ha := z1 (by omega : 0 < 12) h12'; norm_num at ha; linarith
                 have := z1 (u6 r hf a 13 (i - 1)) h1_le10; rw [h2]; norm_num at this; linarith
private lemma b7 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11])
   (a : G.Dart) (hka : Fz r a = 13)
   (hex : ∃ i0 : ZMod 13, y5 r (z5 r a 13 i0) < 0) :
   0 < k9 r a := by
 have hk12 : 12 ≤ 13 := by omega
 have hkinL : inL 13 = true := by decide
 rw [u9 r a 13 hka (by omega)]
 let P : ZMod 13 → ℚ := fun i =>
   if z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 i = 11 then 7 / 2500
   else if z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 i ≠ 11 ∧ z0 r a 13 i ≠ 3 then -7 / 2500
   else if z0 r a 13 (i - 1) ≠ 3 ∧ z0 r a 13 i ≠ 3 then -22 / 1000
   else 0
 rw [m8 _ P]
 have hside_11 : ∀ i : ZMod 13, z0 r a 13 (i - 1) = 11 → z0 r a 13 i = 3 := by
   intro i h11
   rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a 13 i := by have := hf (z5 r a 13 i).symm; change 3 ≤ z0 r a 13 i at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a 13 i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h11] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4; norm_num at h1; linarith
 have hside_11' : ∀ i : ZMod 13, z0 r a 13 i = 11 → z0 r a 13 (i - 1) = 3 := by
   intro i h11
   rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, _, h3, _⟩ | ⟨_, _, hcv⟩
   · omega
   · by_contra hne3
     have hge4 : 4 ≤ z0 r a 13 (i - 1) := by have := hf (z5 r a 13 (i - 1)).symm; change 3 ≤ z0 r a 13 (i - 1) at this; omega
     have hpos : 0 < z4 (k8 r (z5 r a 13 i).fst) := by rw [← z8]; exact hk _
     rw [hcv, h11] at hpos
     have h1 := z1 (by omega : 0 < 4) hge4; norm_num at h1; linarith
 have hnn_le5 : ∀ i : ZMod 13, z0 r a 13 (i - 1) ≠ 3 → z0 r a 13 i ≠ 3 → z0 r a 13 (i - 1) ≤ 5 ∧ z0 r a 13 i ≤ 5 := by
   intro i h1 h2
   rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h3, _, _⟩ | ⟨_, _, hcv⟩
   · exact False.elim (h1 h3)
   · have hpos : 0 < z4 (k8 r (z5 r a 13 i).fst) := by rw [← z8]; exact hk _
     rw [hcv] at hpos
     have hs1_3 : 3 ≤ z0 r a 13 (i - 1) := hf _; have hs2_3 : 3 ≤ z0 r a 13 i := hf _
     constructor
     · by_contra h; have h6 : 6 ≤ z0 r a 13 (i - 1) := by omega
       have h4 : 4 ≤ z0 r a 13 i := by omega
       have ha1 := z1 (by omega : 0 < 6) h6
       have ha2 := z1 (by omega : 0 < 4) h4; norm_num at ha1 ha2; linarith
     · by_contra h; have h6 : 6 ≤ z0 r a 13 i := by omega
       have h4 : 4 ≤ z0 r a 13 (i - 1) := by omega
       have ha1 := z1 (by omega : 0 < 4) h4
       have ha2 := z1 (by omega : 0 < 6) h6; norm_num at ha1 ha2; linarith
 have hdir_bound := i4 r hr hmin hf hmax hk a hka hside_11 hside_11' hnn_le5
 have hnorm : ∀ i : ZMod 13,
     -7 / 1250 ≤ y0 r (z5 r a 13 i) + P i - P (i + 1) := by
   intro i
   have hd := hdir_bound i
   have hin : 0 ≤ w9 r (z5 r a 13 i) := v7 r _
   unfold y0
   by_cases h1 : z0 r a 13 (i - 1) = 11
   · have h2 : z0 r a 13 i = 3 := hside_11 i h1
     rw [if_pos (Or.inl h1)] at hd
     have hPi : P i = 0 := by simp [P, h1, h2]
     by_cases h3 : z0 r a 13 (i + 1) = 11
     · have hPi1 : P (i + 1) = 7 / 2500 := by simp [P, h2, h3]
       have hab := g9 r hr hmin hf hmax hk a 13 hka hk12 i 11 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h1 h2 h3
       unfold z4 at hab; simp at hab
       rw [hPi, hPi1, hab]; norm_num; linarith
     · by_cases h3' : z0 r a 13 (i + 1) = 3
       · have hPi1 : P (i + 1) = 0 := by simp [P, h2, h3']
         have hab := V4 r hr hmin hf hmax hk hno11 a hka i h2 (Or.inl ⟨h1, h3'⟩)
         rw [hPi, hPi1]; linarith
       · have hPi1 : P (i + 1) = -7 / 2500 := by simp [P, h2, h3, h3']
         rw [hPi, hPi1]; linarith
   · by_cases h2 : z0 r a 13 i = 11
     · have h1' : z0 r a 13 (i - 1) = 3 := hside_11' i h2
       rw [if_pos (Or.inr h2)] at hd
       have hPi : P i = 7 / 2500 := by simp [P, h1', h2]
       have h3' : z0 r a 13 (i + 1) = 3 := hside_11 (i + 1) (by rw [add_sub_cancel_right]; exact h2)
       have hPi1 : P (i + 1) = 0 := by simp [P, h2, h3']
       rw [hPi, hPi1]; linarith
     · rw [if_neg (by tauto)] at hd
       by_cases h33 : z0 r a 13 (i - 1) = 3 ∧ z0 r a 13 i = 3
       · rw [if_pos h33] at hd
         have hPi : P i = 0 := by simp [P, h33.1, h33.2]
         have hPi1 : P (i + 1) ≤ 7 / 2500 := by simp only [P]; split_ifs <;> norm_num
         rw [hPi]; linarith
       · rw [if_neg h33] at hd
         by_cases hnn : z0 r a 13 (i - 1) ≠ 3 ∧ z0 r a 13 i ≠ 3
         · rw [if_pos hnn] at hd
           have hPi : P i = -22 / 1000 := by simp [P, hnn.1, hnn.2]
           have hPi1 : P (i + 1) ≤ 0 := by
             by_cases h3 : z0 r a 13 (i + 1) = 3
             · simp [P, hnn.2, h3]
             · simp [P, hnn.2, h3]; norm_num
           rw [hPi]; linarith
         · rw [if_neg hnn] at hd
           by_cases h1_3 : z0 r a 13 (i - 1) = 3
           · have h2_ne3 : z0 r a 13 i ≠ 3 := fun h => h33 ⟨h1_3, h⟩
             have hPi : P i = -7 / 2500 := by simp [P, h1_3, h2, h2_ne3]
             have hPi1 : P (i + 1) ≤ 0 := by
               by_cases h3 : z0 r a 13 (i + 1) = 3
               · simp [P, h2_ne3, h3]
               · simp [P, h2_ne3, h3]; norm_num
             have hd0 : 1 / 1365 ≤ y5 r (z5 r a 13 i) := by
               split_ifs at hd <;> linarith
             rw [hPi]; linarith
           · have h2_3 : z0 r a 13 i = 3 := by
               by_contra hc; exact hnn ⟨h1_3, hc⟩
             have hPi : P i = 0 := by simp [P, h1_3, h2_3]
             by_cases h3 : z0 r a 13 (i + 1) = 11
             · have hPi1 : P (i + 1) = 7 / 2500 := by simp [P, h2_3, h3]
               by_cases h1_10 : z0 r a 13 (i - 1) = 10
               · have hab := a4 r hr hmin hf hmax hk a hka i h1_10 h2_3 h3
                 have hd0 : 1 / 1365 ≤ y5 r (z5 r a 13 i) := by split_ifs at hd <;> linarith
                 rw [hPi, hPi1, hab]; linarith
               · have h1_le9 : z0 r a 13 (i - 1) ≤ 9 := by
                   rcases z9 r hr hmin hf hmax hk a 13 hka hk12 i with ⟨_, h, _, _⟩ | ⟨_, _, hcv⟩
                   · exact False.elim (h1_3 h)
                   · by_contra h; have h12' : 12 ≤ z0 r a 13 (i - 1) := by omega
                     have hpos : 0 < z4 (k8 r (z5 r a 13 i).fst) := by rw [← z8]; exact hk _
                     rw [hcv, h2_3] at hpos
                     have ha := z1 (by omega : 0 < 12) h12'; norm_num at ha; linarith
                 have hd9 : 97 / 8190 ≤ y5 r (z5 r a 13 i) := by
                   split_ifs at hd with ha hb
                   · linarith
                   · linarith
                   · exfalso; exact hb ⟨h1_le9, by omega⟩
                 rw [hPi, hPi1]; linarith
             · have hPi1 : P (i + 1) ≤ 0 := by
                 by_cases h3' : z0 r a 13 (i + 1) = 3
                 · simp [P, h2_3, h3']
                 · simp [P, h2_3, h3, h3']; norm_num
               have hd0 : 1 / 1365 ≤ y5 r (z5 r a 13 i) := by split_ifs at hd <;> linarith
               rw [hPi]; linarith
 have htrig : ∃ i0 : ZMod 13, 92 / 1365 ≤ y0 r (z5 r a 13 i0) + P i0 - P (i0 + 1) := by
   obtain ⟨j0, hj0⟩ := m5 (by decide : 13 % 2 = 1) (fun i : ZMod 13 => decide (z0 r a 13 i = 3))
   by_cases h3 : z0 r a 13 j0 = 3
   · have h3' : z0 r a 13 (j0 + 1) = 3 := by simpa [h3] using hj0.symm
     refine ⟨j0 + 1, ?_⟩
     have hd := hdir_bound (j0 + 1)
     have hin : 0 ≤ w9 r (z5 r a 13 (j0 + 1)) := v7 r _
     unfold y0
     have hs_prev : z0 r a 13 (j0 + 1 - 1) = 3 := by rw [add_sub_cancel_right]; exact h3
     rw [if_neg (by omega), if_pos ⟨hs_prev, h3'⟩] at hd
     have hPi : P (j0 + 1) = 0 := by simp [P, hs_prev, h3']
     by_cases hnext11 : z0 r a 13 (j0 + 1 + 1) = 11
     · have hPi1 : P (j0 + 1 + 1) = 7 / 2500 := by simp [P, h3', hnext11]
       have hab := V4 r hr hmin hf hmax hk hno11 a hka (j0 + 1) h3' (Or.inr ⟨hs_prev, hnext11⟩)
       rw [hPi, hPi1]; linarith
     · have hPi1 : P (j0 + 1 + 1) ≤ 0 := by
         by_cases hn3 : z0 r a 13 (j0 + 1 + 1) = 3
         · simp [P, h3', hn3]
         · simp [P, h3', hnext11, hn3]; norm_num
       rw [hPi]; linarith
   · have h3' : z0 r a 13 (j0 + 1) ≠ 3 := by simpa [h3] using hj0.symm
     let Q : ZMod 13 → Bool := fun i => decide (z0 r a 13 (i - 1) ≠ 3 ∧ z0 r a 13 i ≠ 3)
     have hQt : ∃ i, Q i = true := ⟨j0 + 1, by simp [Q, h3, h3']⟩
     have hQf : ∃ i, Q i = false := by
       obtain ⟨in0, hin0⟩ := hex
       have hd := hdir_bound in0
       have h11 : z0 r a 13 (in0 - 1) = 11 ∨ z0 r a 13 in0 = 11 := by
         by_contra hno; rw [if_neg hno] at hd; split_ifs at hd <;> linarith
       refine ⟨in0, ?_⟩
       rcases h11 with h11l | h11r
       · have h2 := hside_11 in0 h11l; simp [Q, h2]
       · have h1 := hside_11' in0 h11r; simp [Q, h1]
     obtain ⟨_, ⟨i0, hi0f, hi0t⟩⟩ := g7 Q hQt hQf
     have h1t : z0 r a 13 i0 ≠ 3 ∧ z0 r a 13 (i0 + 1) ≠ 3 := by
       have h := hi0t; simp only [Q, add_sub_cancel_right, decide_eq_true_eq] at h; exact h
     have h0f : z0 r a 13 (i0 - 1) = 3 := by
       have h : ¬ (z0 r a 13 (i0 - 1) ≠ 3 ∧ z0 r a 13 i0 ≠ 3) := by
         simpa [Q] using hi0f
       by_contra hc; exact h ⟨hc, h1t.1⟩
     have hne11 : z0 r a 13 i0 ≠ 11 := fun h =>
       h1t.2 (hside_11 (i0 + 1) (by rw [add_sub_cancel_right]; exact h))
     have hle5 : z0 r a 13 i0 ≤ 5 := by
       have h := (hnn_le5 (i0 + 1) (by rw [add_sub_cancel_right]; exact h1t.1) h1t.2).1
       rwa [add_sub_cancel_right] at h
     refine ⟨i0, ?_⟩
     have hd := hdir_bound i0
     have hin : 0 ≤ w9 r (z5 r a 13 i0) := v7 r _
     unfold y0
     rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inl ⟨h0f, hle5⟩)] at hd
     have hPi : P i0 = -7 / 2500 := by simp [P, h0f, hne11, h1t.1]
     have hPi1 : P (i0 + 1) = -22 / 1000 := by simp [P, h1t.1, h1t.2]
     rw [hPi, hPi1]; linarith
 obtain ⟨i0, hi0⟩ := htrig
 have hsum : ∑ i : ZMod 13, (y0 r (z5 r a 13 i) + P i - P (i + 1)) =
     (y0 r (z5 r a 13 i0) + P i0 - P (i0 + 1)) +
     ∑ i ∈ univ.erase i0, (y0 r (z5 r a 13 i) + P i - P (i + 1)) :=
   (Finset.add_sum_erase _ _ (mem_univ i0)).symm
 rw [hsum]
 have hrest : (12 : ℚ) * (-7 / 1250) ≤
     ∑ i ∈ univ.erase i0, (y0 r (z5 r a 13 i) + P i - P (i + 1)) := by
   have h1 := sum_le_sum (fun i (_ : i ∈ univ.erase i0) => hnorm i)
   rw [sum_const, card_erase_of_mem (mem_univ i0), card_univ, ZMod.card,
     nsmul_eq_mul] at h1
   norm_num at h1 ⊢; linarith
 linarith
private lemma b6 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (a : G.Dart) (hka : Fz r a = 19)
   (hex : ∃ i0 : ZMod 19, y5 r (z5 r a 19 i0) < 0) :
   0 < k9 r a := by
 have hk12 : 12 ≤ 19 := by omega
 have hkinL : inL 19 = true := by decide
 rw [u9 r a 19 hka (by omega)]
 let isAlt : ZMod 19 → Bool := fun i =>
   decide ((z0 r a 19 (i - 1) = 4 ∧ z0 r a 19 i = 5) ∨ (z0 r a 19 (i - 1) = 5 ∧ z0 r a 19 i = 4))
 have hdir_bound : ∀ i : ZMod 19,
     (if isAlt i = true then -11 / 6384
      else if (z0 r a 19 (i - 1) = 4 ∨ z0 r a 19 (i - 1) = 5 ∨ z0 r a 19 i = 4 ∨ z0 r a 19 i = 5) then 61 / 1596
      else 0) ≤ y5 r (z5 r a 19 i) := by
   intro i
   unfold y5; rw [w0 hka i]
   set L := k8 r (z5 r a 19 i).fst
   have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a 19 i).fst
   have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
     rw [v6]; have := hmin (z5 r a 19 i).fst; have := k7 r hf hk (z5 r a 19 i).fst; omega
   have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
     obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
   have hpos : 0 < z4 L := by rw [← z8]; exact hk _
   have hmem : 19 ∈ L := (v4 r _ 19).mpr ⟨z5 r a 19 i, rfl, w0 hka i⟩
   rcases k5 hLs hlen hge hpos hk12 hkinL hmem with
     ⟨_, h17, _⟩ | ⟨h45, _, hdv⟩ | ⟨h35, hdv⟩ | hdv
   · omega
   · rw [hdv]
     have halt : isAlt i = true := by
       rcases z9 r hr hmin hf hmax hk a 19 hka hk12 i with ⟨_, _, _, hfv⟩ | ⟨_, hp, _⟩
       · change L = _ at hfv; rw [h45] at hfv; simp at hfv
       · change L.Perm _ at hp; rw [h45] at hp
         have h1m : z0 r a 19 (i - 1) ∈ ([4, 5, 19] : List ℕ) := hp.mem_iff.mpr (by simp)
         have h2m : z0 r a 19 i ∈ ([4, 5, 19] : List ℕ) := hp.mem_iff.mpr (by simp)
         have hc4 : ([z0 r a 19 (i - 1), z0 r a 19 i, 19] : List ℕ).count 4 = 1 := by rw [← hp.count_eq]; decide
         have hc5 : ([z0 r a 19 (i - 1), z0 r a 19 i, 19] : List ℕ).count 5 = 1 := by rw [← hp.count_eq]; decide
         simp only [mem_cons, not_mem_nil, or_false] at h1m h2m
         simp only [isAlt, decide_eq_true_eq]
         rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
         · rw [h1, h2] at hc5; simp at hc5
         · exact Or.inl ⟨h1, h2⟩
         · rw [h1, h2] at hc5; simp at hc5
         · exact Or.inr ⟨h1, h2⟩
         · rw [h1, h2] at hc4; simp at hc4
         · rw [h1, h2] at hc4; simp at hc4
         · rw [h1, h2] at hc5; simp at hc5
         · rw [h1, h2] at hc4; simp at hc4
         · rw [h1, h2] at hc4; simp at hc4
     rw [if_pos halt]
   · rw [hdv]; split_ifs <;> norm_num
   · rw [hdv]
     rcases z9 r hr hmin hf hmax hk a 19 hka hk12 i with ⟨_, hs1, hs2, hfv⟩ | ⟨_, hp, hcv⟩
     · change L = _ at hfv; rw [hfv]; unfold z4; simp; rw [if_neg (by simp [isAlt, hs1, hs2]), if_neg (by omega)]; norm_num
     · change z4 L = _ at hcv; change L.Perm _ at hp; by_cases halt : isAlt i = true
       · exfalso
         have h45' : (z0 r a 19 (i - 1) = 4 ∧ z0 r a 19 i = 5) ∨ (z0 r a 19 (i - 1) = 5 ∧ z0 r a 19 i = 4) := by simpa [isAlt] using halt
         have hL45 : L = [4, 5, 19] := by
           rcases h45' with ⟨h1, h2⟩ | ⟨h1, h2⟩
           · rw [h1, h2] at hp; exact z3 hLs (by decide) hp
           · rw [h1, h2] at hp; exact z3 hLs (by decide) (hp.trans u4.2.2.2.2)
         rw [hL45] at hdv; unfold y6 u5 z4 at hdv; norm_num at hdv
       · rw [if_neg halt, hcv]
         have hnot45 : ¬ ((z0 r a 19 (i - 1) = 4 ∧ z0 r a 19 i = 5) ∨ (z0 r a 19 (i - 1) = 5 ∧ z0 r a 19 i = 4)) := by simpa [isAlt] using halt
         by_cases h45 : z0 r a 19 (i - 1) = 4 ∨ z0 r a 19 (i - 1) = 5 ∨ z0 r a 19 i = 4 ∨ z0 r a 19 i = 5
         · rw [if_pos h45]
           have hs1_3 : 3 ≤ z0 r a 19 (i - 1) := hf _; have hs2_3 : 3 ≤ z0 r a 19 i := hf _
           rcases h45 with h1 | h1 | h2 | h2
           · have h2_le4 : z0 r a 19 i ≤ 4 := by
               by_contra h; have h6 : 6 ≤ z0 r a 19 i := by omega
               rw [hcv, h1] at hpos; have ha := z1 (by omega : 0 < 6) h6; norm_num at ha; linarith
             have := z1 (u6 r hf a 19 i) h2_le4; rw [h1]; norm_num at this; linarith
           · have h2_eq3 : z0 r a 19 i = 3 := by
               by_contra h; have h5 : 5 ≤ z0 r a 19 i := by omega
               rw [hcv, h1] at hpos; have ha := z1 (by omega : 0 < 5) h5; norm_num at ha; linarith
             rw [h1, h2_eq3]; norm_num
           · have h1_le4 : z0 r a 19 (i - 1) ≤ 4 := by
               by_contra h; have h6 : 6 ≤ z0 r a 19 (i - 1) := by omega
               rw [hcv, h2] at hpos; have ha := z1 (by omega : 0 < 6) h6; norm_num at ha; linarith
             have := z1 (u6 r hf a 19 (i - 1)) h1_le4; rw [h2]; norm_num at this; linarith
           · have h1_eq3 : z0 r a 19 (i - 1) = 3 := by
               by_contra h; have h5 : 5 ≤ z0 r a 19 (i - 1) := by omega
               rw [hcv, h2] at hpos; have ha := z1 (by omega : 0 < 5) h5; norm_num at ha; linarith
             rw [h1_eq3, h2]; norm_num
         · rw [if_neg h45]
           have h1_le8 : z0 r a 19 (i - 1) = 3 ∨ z0 r a 19 i = 3 := by
             by_contra h; push Not at h
             have h16 : 6 ≤ z0 r a 19 (i - 1) := by have := hf (z5 r a 19 (i - 1)).symm; change 3 ≤ z0 r a 19 (i - 1) at this; omega
             have h26 : 6 ≤ z0 r a 19 i := by have := hf (z5 r a 19 i).symm; change 3 ≤ z0 r a 19 i at this; omega
             rw [hcv] at hpos
             have ha1 := z1 (by omega : 0 < 6) h16
             have ha2 := z1 (by omega : 0 < 6) h26; norm_num at ha1 ha2; linarith
           rcases h1_le8 with h1 | h2
           · have h2_le8 : z0 r a 19 i ≤ 8 := by
               by_contra h; have h9 : 9 ≤ z0 r a 19 i := by omega
               rw [hcv, h1] at hpos
               have ha := z1 (by omega : 0 < 9) h9; norm_num at ha; linarith
             have := z1 (u6 r hf a 19 i) h2_le8; rw [h1]; norm_num at this; linarith
           · have h1_le8' : z0 r a 19 (i - 1) ≤ 8 := by
               by_contra h; have h9 : 9 ≤ z0 r a 19 (i - 1) := by omega
               rw [hcv, h2] at hpos
               have ha := z1 (by omega : 0 < 9) h9; norm_num at ha; linarith
             have := z1 (u6 r hf a 19 (i - 1)) h1_le8'; rw [h2]; norm_num at this; linarith
 have hbound : ∀ i : ZMod 19,
     (if isAlt i = true then -11 / 6384
      else if (z0 r a 19 (i - 1) = 4 ∨ z0 r a 19 (i - 1) = 5 ∨ z0 r a 19 i = 4 ∨ z0 r a 19 i = 5) then 61 / 1596
      else 0) ≤ y0 r (z5 r a 19 i) := fun i => by
   unfold y0; linarith [hdir_bound i, v7 r (z5 r a 19 i)]
 have hAt : ∃ i, isAlt i = true := by
   obtain ⟨i0, hi0⟩ := hex; refine ⟨i0, ?_⟩
   by_contra h; have hb := hdir_bound i0; rw [if_neg h] at hb; split_ifs at hb <;> linarith
 have hAf : ∃ i, isAlt i = false := by
   obtain ⟨j0, hj0⟩ := m5 (by decide : 19 % 2 = 1) (fun i : ZMod 19 => decide (z0 r a 19 i = 4))
   refine ⟨j0 + 1, ?_⟩
   by_cases h4 : z0 r a 19 j0 = 4
   · have h4' : z0 r a 19 (j0 + 1) = 4 := by simpa [h4] using hj0.symm
     simp [isAlt, h4, h4']
   · have h4' : z0 r a 19 (j0 + 1) ≠ 4 := by simpa [h4] using hj0.symm
     simp [isAlt, h4, h4']
 obtain ⟨⟨i0, hi0t, hi0f⟩, _⟩ := g7 isAlt hAt hAf
 have hi01 : 61 / 1596 ≤ y0 r (z5 r a 19 (i0 + 1)) := by
   have hb := hbound (i0 + 1)
   rw [if_neg (by simp [hi0f])] at hb
   have h45 : z0 r a 19 (i0 + 1 - 1) = 4 ∨ z0 r a 19 (i0 + 1 - 1) = 5 ∨ z0 r a 19 (i0 + 1) = 4 ∨ z0 r a 19 (i0 + 1) = 5 := by
     rw [add_sub_cancel_right]
     have ht : (z0 r a 19 (i0 - 1) = 4 ∧ z0 r a 19 i0 = 5) ∨ (z0 r a 19 (i0 - 1) = 5 ∧ z0 r a 19 i0 = 4) := by simpa [isAlt] using hi0t
     rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
   rw [if_pos h45] at hb; exact hb
 have hall : ∀ i : ZMod 19, -11 / 6384 ≤ y0 r (z5 r a 19 i) := by
   intro i; have hb := hbound i; split_ifs at hb <;> linarith
 have hsum : ∑ i : ZMod 19, y0 r (z5 r a 19 i) =
     y0 r (z5 r a 19 (i0 + 1)) +
     ∑ i ∈ univ.erase (i0 + 1), y0 r (z5 r a 19 i) :=
   (Finset.add_sum_erase _ _ (mem_univ (i0 + 1))).symm
 rw [hsum]
 have hrest : (18 : ℚ) * (-11 / 6384) ≤
     ∑ i ∈ univ.erase (i0 + 1), y0 r (z5 r a 19 i) := by
   have h1 := sum_le_sum (fun i (_ : i ∈ univ.erase (i0 + 1)) => hall i)
   rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
     nsmul_eq_mul] at h1
   norm_num at h1 ⊢; linarith
 linarith
private lemma b8 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11])
   (a : G.Dart) (hka : Fz r a = 11)
   (hex : ∃ i0 : ZMod 11, y5 r (z5 r a 11 i0) < 0) :
   0 < k9 r a := by
 rw [u9 r a 11 hka (by omega)]
 let isAlt : ZMod 11 → Bool := fun i =>
   decide ((z0 r a 11 (i - 1) = 4 ∧ z0 r a 11 i = 6) ∨ (z0 r a 11 (i - 1) = 6 ∧ z0 r a 11 i = 4))
 have hdir_bound : ∀ i : ZMod 11,
     (if isAlt i = true then -3 / 1540
      else if (z0 r a 11 (i - 1) = 4 ∨ z0 r a 11 (i - 1) = 6 ∨ z0 r a 11 i = 4 ∨ z0 r a 11 i = 6) then 29 / 924
      else 0) ≤ y5 r (z5 r a 11 i) := by
   intro i
   unfold y5; rw [w0 hka i]
   set L := k8 r (z5 r a 11 i).fst
   have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a 11 i).fst
   have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
     rw [v6]; have := hmin (z5 r a 11 i).fst; have := k7 r hf hk (z5 r a 11 i).fst; omega
   have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
     obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
   have hle : ∀ x ∈ L, x ≤ 105 := fun x hx => by
     obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hmax d
   have hpos : 0 < z4 L := by rw [← z8]; exact hk _
   have hsides := v9 r a 11 hka (by omega) i
   by_cases h46 : z0 r a 11 (i - 1) = 4 ∨ z0 r a 11 (i - 1) = 6 ∨ z0 r a 11 i = 4 ∨ z0 r a 11 i = 6
   ·
     have hdeg3 : Nat.card (G.neighborSet (z5 r a 11 i).fst) = 3 ∧
         L.Perm [z0 r a 11 (i - 1), z0 r a 11 i, 11] ∧
         z4 L = -1 / 2 + (z0 r a 11 (i - 1) : ℚ)⁻¹ + (z0 r a 11 i : ℚ)⁻¹ + (11 : ℚ)⁻¹ := by
       rcases v5 r hr hmin hf hmax hk (z5 r a 11 i) with ⟨h3, hp⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
       · rw [hsides.1, hsides.2.1, hsides.2.2] at hp
         have hp' : L.Perm [z0 r a 11 (i - 1), z0 r a 11 i, 11] := hp.trans u4.1
         exact ⟨h3, hp', by rw [y9 hp']; unfold z4; simp; ring⟩
       · exfalso
         rw [hsides.1, hsides.2.1, hsides.2.2] at hp
         rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
         set x := Fz r (r (r (z5 r a 11 i)))
         have hx3 : 3 ≤ x := hf _; have h1_3 : 3 ≤ z0 r a 11 (i - 1) := hf _; have h2_3 : 3 ≤ z0 r a 11 i := hf _
         rcases h46 with h | h | h | h
         · rw [h] at hpos
           have hx_eq3 : x = 3 := by
             by_contra hn; have h4' : 4 ≤ x := by omega
             have ha := z1 (by omega : 0 < 4) h4'
             have hb := z1 (by omega : 0 < 3) h2_3; norm_num at ha hb; linarith
           have h2_eq3 : z0 r a 11 i = 3 := by
             by_contra hn; have h4' : 4 ≤ z0 r a 11 i := by omega
             have ha := z1 (by omega : 0 < 4) h4'
             rw [hx_eq3] at hpos; norm_num at ha; linarith
           rw [h, h2_eq3, hx_eq3] at hp
           exact hno11 _ (z3 hLs (by decide)
             (hp.trans ((List.Perm.swap 3 11 [3, 4]).trans
               ((List.Perm.cons 3 (List.Perm.swap 3 11 [4])).trans
                 (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 4 11 [])))))))
         · rw [h] at hpos
           have ha := z1 (by omega : 0 < 3) h2_3
           have hb := z1 (by omega : 0 < 3) hx3; norm_num at ha hb; linarith
         · rw [h] at hpos
           have hx_eq3 : x = 3 := by
             by_contra hn; have h4' : 4 ≤ x := by omega
             have ha := z1 (by omega : 0 < 4) h4'
             have hb := z1 (by omega : 0 < 3) h1_3; norm_num at ha hb; linarith
           have h1_eq3 : z0 r a 11 (i - 1) = 3 := by
             by_contra hn; have h4' : 4 ≤ z0 r a 11 (i - 1) := by omega
             have ha := z1 (by omega : 0 < 4) h4'
             rw [hx_eq3] at hpos; norm_num at ha; linarith
           rw [h, h1_eq3, hx_eq3] at hp
           exact hno11 _ (z3 hLs (by decide)
             (hp.trans ((List.Perm.swap 4 11 [3, 3]).trans
               ((List.Perm.cons 4 (List.Perm.swap 3 11 [3])).trans
                 ((List.Perm.cons 4 (List.Perm.cons 3 (List.Perm.swap 3 11 []))).trans
                   ((List.Perm.swap 3 4 [3, 11]).trans
                     (List.Perm.cons 3 (List.Perm.swap 3 4 [11]))))))))
         · rw [h] at hpos
           have ha := z1 (by omega : 0 < 3) h1_3
           have hb := z1 (by omega : 0 < 3) hx3; norm_num at ha hb; linarith
       · exfalso
         rw [hsides.1, hsides.2.1, hsides.2.2] at hp
         rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
         have ha := z1 (by omega : 0 < 3) (q3 r hf a 11 (i - 1))
         have hb := z1 (by omega : 0 < 3) (q3 r hf a 11 i)
         have hc := z1 (by omega : 0 < 3) (hf (r (r (z5 r a 11 i))))
         have hd := z1 (by omega : 0 < 3) (hf (r (r (r (z5 r a 11 i)))))
         norm_num at ha hb hc hd; linarith
     obtain ⟨_, hp, hcv⟩ := hdeg3
     have h1_3 : 3 ≤ z0 r a 11 (i - 1) := hf _; have h2_3 : 3 ≤ z0 r a 11 i := hf _
     have hpair_cases : (z0 r a 11 (i - 1) = 4 ∧ z0 r a 11 i = 6) ∨ (z0 r a 11 (i - 1) = 6 ∧ z0 r a 11 i = 4) ∨
         (z0 r a 11 (i - 1) = 4 ∧ z0 r a 11 i = 4) ∨
         (z0 r a 11 (i - 1) = 4 ∧ (z0 r a 11 i = 3 ∨ z0 r a 11 i = 5)) ∨ (z0 r a 11 i = 4 ∧ (z0 r a 11 (i - 1) = 3 ∨ z0 r a 11 (i - 1) = 5)) ∨
         (z0 r a 11 (i - 1) = 6 ∧ z0 r a 11 i = 3) ∨ (z0 r a 11 i = 6 ∧ z0 r a 11 (i - 1) = 3) := by
       rw [hcv] at hpos
       rcases h46 with h1 | h1 | h2 | h2
       · have h2_le6 : z0 r a 11 i ≤ 6 := by
           by_contra h; have h7 : 7 ≤ z0 r a 11 i := by omega
           rw [h1] at hpos
           have ha := z1 (by omega : 0 < 7) h7; norm_num at ha; linarith
         omega
       · have h2_le4 : z0 r a 11 i ≤ 4 := by
           by_contra h; have h5 : 5 ≤ z0 r a 11 i := by omega
           rw [h1] at hpos
           have ha := z1 (by omega : 0 < 5) h5; norm_num at ha; linarith
         omega
       · have h1_le6 : z0 r a 11 (i - 1) ≤ 6 := by
           by_contra h; have h7 : 7 ≤ z0 r a 11 (i - 1) := by omega
           rw [h2] at hpos
           have ha := z1 (by omega : 0 < 7) h7; norm_num at ha; linarith
         omega
       · have h1_le4 : z0 r a 11 (i - 1) ≤ 4 := by
           by_contra h; have h5 : 5 ≤ z0 r a 11 (i - 1) := by omega
           rw [h2] at hpos
           have ha := z1 (by omega : 0 < 5) h5; norm_num at ha; linarith
         omega
     rcases hpair_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
     · have hL : L = [4, 6, 11] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
       rw [if_pos (by simp [isAlt, h1, h2]), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 6, 11] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.2)
       rw [if_pos (by simp [isAlt, h1, h2]), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 4, 11] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [3, 4, 11] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.2)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 11] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [3, 4, 11] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 11] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.2)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [3, 6, 11] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.2)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [3, 6, 11] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos h46, hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
   · rw [if_neg (by simp only [isAlt, decide_eq_true_eq]; tauto), if_neg h46]
     by_cases hdef : z4 L < 1 / 105
     · obtain ⟨a1, b1, c1, hL, hcas⟩ := m3 hLs hlen hge hle (hno11 _) hpos hdef
       have h11m : 11 ∈ L := (v4 r _ 11).mpr ⟨z5 r a 11 i, rfl, hsides.1⟩
       rw [hL] at h11m ⊢
       rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
           ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
           ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
       · simp at h11m; omega
       · simp at h11m; omega
       · subst hc; simp at h11m
       · subst hc; simp at h11m
       · simp at h11m
       · subst hc; unfold y6 u5; norm_num [k2, inL, u3]
       · subst hc; unfold y6 u5; norm_num [k2, inL, u3]
       · subst hc; simp at h11m
       · subst hc; simp at h11m
       · subst hc; simp at h11m
       · exfalso
         rcases v5 r hr hmin hf hmax hk (z5 r a 11 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
         · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
           have h4m : 4 ∈ [11, z0 r a 11 i, z0 r a 11 (i - 1)] := hp.mem_iff.mp (by simp)
           simp only [mem_cons, not_mem_nil, or_false] at h4m
           rcases h4m with h | h | h <;> tauto
         · have : L.length = 4 := by rw [v6]; exact h4
           rw [hL] at this; simp at this
         · have : L.length = 5 := by rw [v6]; exact h5
           rw [hL] at this; simp at this
       · simp at h11m
     · exact j7 (by linarith) 11
 have hbound : ∀ i : ZMod 11,
     (if isAlt i = true then -3 / 1540
      else if (z0 r a 11 (i - 1) = 4 ∨ z0 r a 11 (i - 1) = 6 ∨ z0 r a 11 i = 4 ∨ z0 r a 11 i = 6) then 29 / 924
      else 0) ≤ y0 r (z5 r a 11 i) := fun i => by
   unfold y0; linarith [hdir_bound i, v7 r (z5 r a 11 i)]
 have hAt : ∃ i, isAlt i = true := by
   obtain ⟨i0, hi0⟩ := hex; refine ⟨i0, ?_⟩
   by_contra h; have hb := hdir_bound i0; rw [if_neg h] at hb; split_ifs at hb <;> linarith
 have hAf : ∃ i, isAlt i = false := by
   obtain ⟨j0, hj0⟩ := m5 (by decide : 11 % 2 = 1) (fun i : ZMod 11 => decide (z0 r a 11 i = 4))
   refine ⟨j0 + 1, ?_⟩
   by_cases h4 : z0 r a 11 j0 = 4
   · have h4' : z0 r a 11 (j0 + 1) = 4 := by simpa [h4] using hj0.symm
     simp [isAlt, h4, h4']
   · have h4' : z0 r a 11 (j0 + 1) ≠ 4 := by simpa [h4] using hj0.symm
     simp [isAlt, h4, h4']
 obtain ⟨⟨i0, hi0t, hi0f⟩, _⟩ := g7 isAlt hAt hAf
 have hi01 : 29 / 924 ≤ y0 r (z5 r a 11 (i0 + 1)) := by
   have hb := hbound (i0 + 1)
   rw [if_neg (by simp [hi0f])] at hb
   have h46 : z0 r a 11 (i0 + 1 - 1) = 4 ∨ z0 r a 11 (i0 + 1 - 1) = 6 ∨ z0 r a 11 (i0 + 1) = 4 ∨ z0 r a 11 (i0 + 1) = 6 := by
     rw [add_sub_cancel_right]
     have ht : (z0 r a 11 (i0 - 1) = 4 ∧ z0 r a 11 i0 = 6) ∨ (z0 r a 11 (i0 - 1) = 6 ∧ z0 r a 11 i0 = 4) := by simpa [isAlt] using hi0t
     rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
   rw [if_pos h46] at hb; exact hb
 have hall : ∀ i : ZMod 11, -3 / 1540 ≤ y0 r (z5 r a 11 i) := by
   intro i; have hb := hbound i; split_ifs at hb <;> linarith
 have hsum : ∑ i : ZMod 11, y0 r (z5 r a 11 i) =
     y0 r (z5 r a 11 (i0 + 1)) +
     ∑ i ∈ univ.erase (i0 + 1), y0 r (z5 r a 11 i) :=
   (Finset.add_sum_erase _ _ (mem_univ (i0 + 1))).symm
 rw [hsum]
 have hrest : (10 : ℚ) * (-3 / 1540) ≤
     ∑ i ∈ univ.erase (i0 + 1), y0 r (z5 r a 11 i) := by
   have h1 := sum_le_sum (fun i (_ : i ∈ univ.erase (i0 + 1)) => hall i)
   rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
     nsmul_eq_mul] at h1
   norm_num at h1 ⊢; linarith
 linarith
private lemma i9 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11])
   (a : G.Dart) (hka : Fz r a = 9) (i : ZMod 9) :
   let isAlt : ZMod 9 → Bool := fun j =>
     decide ((z0 r a 9 (j - 1) = 4 ∧ z0 r a 9 j = 7) ∨
             (z0 r a 9 (j - 1) = 7 ∧ z0 r a 9 j = 4))
   (if isAlt i = true then -1 / 180
    else if (z0 r a 9 (i - 1) = 4 ∧ z0 r a 9 i = 4) ∨
            (z0 r a 9 (i - 1) = 7 ∧ z0 r a 9 i ≠ 4) ∨
            (z0 r a 9 (i - 1) ≠ 4 ∧ z0 r a 9 i = 7) then 7 / 90
    else if z0 r a 9 (i - 1) = 4 ∨ z0 r a 9 i = 4 then 23 / 1260
    else 0) ≤ y5 r (z5 r a 9 i) := by
 intro isAlt
 unfold y5; rw [w0 hka i]
 set L := k8 r (z5 r a 9 i).fst
 have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a 9 i).fst
 have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
   rw [v6]; have := hmin (z5 r a 9 i).fst; have := k7 r hf hk (z5 r a 9 i).fst; omega
 have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
   obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
 have hle : ∀ x ∈ L, x ≤ 105 := fun x hx => by
   obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hmax d
 have hpos : 0 < z4 L := by rw [← z8]; exact hk _
 have hsides := v9 r a 9 hka (by omega) i
 by_cases h47 : z0 r a 9 (i - 1) = 4 ∨ z0 r a 9 (i - 1) = 7 ∨ z0 r a 9 i = 4 ∨ z0 r a 9 i = 7
 · rcases v5 r hr hmin hf hmax hk (z5 r a 9 i) with ⟨h3, hp⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
   · rw [hsides.1, hsides.2.1, hsides.2.2] at hp
     have hp' : L.Perm [z0 r a 9 (i - 1), z0 r a 9 i, 9] := hp.trans u4.1
     have hcv : z4 L = -1 / 2 + (z0 r a 9 (i - 1) : ℚ)⁻¹ + (z0 r a 9 i : ℚ)⁻¹ + (9 : ℚ)⁻¹ := by
       rw [y9 hp']; unfold z4; simp; ring
     rw [hcv] at hpos
     have h1_3 : 3 ≤ z0 r a 9 (i - 1) := hf _; have h2_3 : 3 ≤ z0 r a 9 i := hf _
     have hpc : (z0 r a 9 (i - 1) = 4 ∧ z0 r a 9 i = 7) ∨ (z0 r a 9 (i - 1) = 7 ∧ z0 r a 9 i = 4) ∨
         (z0 r a 9 (i - 1) = 4 ∧ z0 r a 9 i = 4) ∨ (z0 r a 9 (i - 1) = 7 ∧ z0 r a 9 i = 3) ∨ (z0 r a 9 i = 7 ∧ z0 r a 9 (i - 1) = 3) ∨
         (z0 r a 9 (i - 1) = 4 ∧ (z0 r a 9 i = 3 ∨ z0 r a 9 i = 5 ∨ z0 r a 9 i = 6)) ∨
         (z0 r a 9 i = 4 ∧ (z0 r a 9 (i - 1) = 3 ∨ z0 r a 9 (i - 1) = 5 ∨ z0 r a 9 (i - 1) = 6)) := by
       rcases h47 with h1 | h1 | h2 | h2
       · have h2_le7 : z0 r a 9 i ≤ 7 := by
           by_contra h; have h8 : 8 ≤ z0 r a 9 i := by omega
           rw [h1] at hpos
           have ha := z1 (by omega : 0 < 8) h8; norm_num at ha; linarith
         omega
       · have h2_le4 : z0 r a 9 i ≤ 4 := by
           by_contra h; have h5 : 5 ≤ z0 r a 9 i := by omega
           rw [h1] at hpos
           have ha := z1 (by omega : 0 < 5) h5; norm_num at ha; linarith
         omega
       · have h1_le7 : z0 r a 9 (i - 1) ≤ 7 := by
           by_contra h; have h8 : 8 ≤ z0 r a 9 (i - 1) := by omega
           rw [h2] at hpos
           have ha := z1 (by omega : 0 < 8) h8; norm_num at ha; linarith
         omega
       · have h1_le4 : z0 r a 9 (i - 1) ≤ 4 := by
           by_contra h; have h5 : 5 ≤ z0 r a 9 (i - 1) := by omega
           rw [h2] at hpos
           have ha := z1 (by omega : 0 < 5) h5; norm_num at ha; linarith
         omega
     rcases hpc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ |
         ⟨h1, h2 | h2 | h2⟩ | ⟨h2, h1 | h1 | h1⟩
     · have hL : L = [4, 7, 9] := z3 hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
       rw [if_pos (by simp [isAlt, h1, h2]), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 7, 9] := z3 hLs (by decide)
         (by rw [h1, h2] at hp'; exact hp'.trans u4.2.2.2.2)
       rw [if_pos (by simp [isAlt, h1, h2]), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 4, 9] := z3 hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inl ⟨h1, h2⟩), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [3, 7, 9] := z3 hLs (by decide)
         (by rw [h1, h2] at hp'; exact hp'.trans u4.2.2.2.2)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inl ⟨h1, by omega⟩)), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [3, 7, 9] := z3 hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inr ⟨by omega, h2⟩)), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [3, 4, 9] := z3 hLs (by decide)
         (by rw [h1, h2] at hp'; exact hp'.trans u4.2.2.2.2)
       rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inl h1), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 9] := z3 hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
       rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inl h1), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 6, 9] := z3 hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
       rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inl h1), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [3, 4, 9] := z3 hLs (by decide) (by rw [h1, h2] at hp'; exact hp')
       rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inr h2), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 9] := z3 hLs (by decide)
         (by rw [h1, h2] at hp'; exact hp'.trans u4.2.2.2.2)
       rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inr h2), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 6, 9] := z3 hLs (by decide)
         (by rw [h1, h2] at hp'; exact hp'.trans u4.2.2.2.2)
       rw [if_neg (by simp [isAlt, h1, h2]), if_neg (by omega), if_pos (Or.inr h2), hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
   ·
     rw [hsides.1, hsides.2.1, hsides.2.2] at hp
     rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
     set x := Fz r (r (r (z5 r a 9 i)))
     have hx3 : 3 ≤ x := hf _; have h1_3 : 3 ≤ z0 r a 9 (i - 1) := hf _; have h2_3 : 3 ≤ z0 r a 9 i := hf _
     rcases h47 with h | h | h | h
     · rw [h] at hpos
       have hx_eq3 : x = 3 := by
         by_contra hn; have h4' : 4 ≤ x := by omega
         have ha := z1 (by omega : 0 < 4) h4'
         have hb := z1 (by omega : 0 < 3) h2_3; norm_num at ha hb; linarith
       have h2_eq3 : z0 r a 9 i = 3 := by
         by_contra hn; have h4' : 4 ≤ z0 r a 9 i := by omega
         have ha := z1 (by omega : 0 < 4) h4'
         rw [hx_eq3] at hpos; norm_num at ha; linarith
       have hL : L = [3, 3, 4, 9] := z3 hLs (by decide)
         (by rw [h, h2_eq3, hx_eq3] at hp
             exact hp.trans ((List.Perm.swap 3 9 [3, 4]).trans
               ((List.Perm.cons 3 (List.Perm.swap 3 9 [4])).trans
                 (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 4 9 []))))))
       rw [if_neg (by simp [isAlt, h, h2_eq3]), if_neg (by omega), if_pos (Or.inl h), hL]
       unfold y6 u5 z4; norm_num [k2, inL, u3]
     · exfalso; rw [h] at hpos
       have ha := z1 (by omega : 0 < 3) h2_3
       have hb := z1 (by omega : 0 < 3) hx3; norm_num at ha hb; linarith
     · rw [h] at hpos
       have hx_eq3 : x = 3 := by
         by_contra hn; have h4' : 4 ≤ x := by omega
         have ha := z1 (by omega : 0 < 4) h4'
         have hb := z1 (by omega : 0 < 3) h1_3; norm_num at ha hb; linarith
       have h1_eq3 : z0 r a 9 (i - 1) = 3 := by
         by_contra hn; have h4' : 4 ≤ z0 r a 9 (i - 1) := by omega
         have ha := z1 (by omega : 0 < 4) h4'
         rw [hx_eq3] at hpos; norm_num at ha; linarith
       have hL : L = [3, 3, 4, 9] := z3 hLs (by decide)
         (by rw [h, h1_eq3, hx_eq3] at hp
             exact hp.trans ((List.Perm.swap 4 9 [3, 3]).trans
               ((List.Perm.cons 4 (List.Perm.swap 3 9 [3])).trans
                 ((List.Perm.cons 4 (List.Perm.cons 3 (List.Perm.swap 3 9 []))).trans
                   ((List.Perm.swap 3 4 [3, 9]).trans
                     (List.Perm.cons 3 (List.Perm.swap 3 4 [9])))))))
       rw [if_neg (by simp [isAlt, h, h1_eq3]), if_neg (by omega), if_pos (Or.inr h), hL]
       unfold y6 u5 z4; norm_num [k2, inL, u3]
     · exfalso; rw [h] at hpos
       have ha := z1 (by omega : 0 < 3) h1_3
       have hb := z1 (by omega : 0 < 3) hx3; norm_num at ha hb; linarith
   · exfalso
     rw [hsides.1, hsides.2.1, hsides.2.2] at hp
     rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
     have ha := z1 (by omega : 0 < 3) (q3 r hf a 9 (i - 1))
     have hb := z1 (by omega : 0 < 3) (q3 r hf a 9 i)
     have hc := z1 (by omega : 0 < 3) (hf (r (r (z5 r a 9 i))))
     have hd := z1 (by omega : 0 < 3) (hf (r (r (r (z5 r a 9 i)))))
     norm_num at ha hb hc hd; linarith
 · rw [if_neg (by simp only [isAlt, decide_eq_true_eq]; tauto), if_neg (by tauto), if_neg (by tauto)]
   by_cases hdef : z4 L < 1 / 105
   · obtain ⟨a1, b1, c1, hL, hcas⟩ := m3 hLs hlen hge hle (hno11 _) hpos hdef
     have h9m : 9 ∈ L := (v4 r _ 9).mpr ⟨z5 r a 9 i, rfl, hsides.1⟩
     rw [hL] at h9m ⊢
     rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
         ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
         ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
     · simp at h9m; omega
     · simp at h9m; omega
     · subst hc; unfold y6 u5; norm_num [k2, inL, u3]
     · subst hc; unfold y6 u5; norm_num [k2, inL, u3]
     · simp at h9m
     · subst hc; simp at h9m
     · subst hc; simp at h9m
     · subst hc; simp at h9m
     · subst hc; simp at h9m
     · subst hc; simp at h9m
     · simp at h9m
     · exfalso
       rcases v5 r hr hmin hf hmax hk (z5 r a 9 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
       · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
         have h4m : 4 ∈ [9, z0 r a 9 i, z0 r a 9 (i - 1)] := hp.mem_iff.mp (by simp)
         simp only [mem_cons, not_mem_nil, or_false] at h4m
         rcases h4m with h | h | h <;> tauto
       · have : L.length = 4 := by rw [v6]; exact h4
         rw [hL] at this; simp at this
       · have : L.length = 5 := by rw [v6]; exact h5
         rw [hL] at this; simp at this
   · exact j7 (by linarith) 9
private lemma c3 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11])
   (a : G.Dart) (hka : Fz r a = 9)
   (hex : ∃ i0 : ZMod 9, y5 r (z5 r a 9 i0) < 0) :
   0 < k9 r a := by
 classical
 rw [u9 r a 9 hka (by omega)]
 let isAlt : ZMod 9 → Bool := fun i =>
   decide ((z0 r a 9 (i - 1) = 4 ∧ z0 r a 9 i = 7) ∨ (z0 r a 9 (i - 1) = 7 ∧ z0 r a 9 i = 4))
 have hdir_bound : ∀ i : ZMod 9,
     (if isAlt i = true then -1 / 180
      else if (z0 r a 9 (i - 1) = 4 ∧ z0 r a 9 i = 4) ∨ (z0 r a 9 (i - 1) = 7 ∧ z0 r a 9 i ≠ 4) ∨ (z0 r a 9 (i - 1) ≠ 4 ∧ z0 r a 9 i = 7) then 7 / 90
      else if z0 r a 9 (i - 1) = 4 ∨ z0 r a 9 i = 4 then 23 / 1260
      else 0) ≤ y5 r (z5 r a 9 i) :=
   i9 r hr hmin hf hmax hk hno11 a hka
 have hbound : ∀ i : ZMod 9,
     (if isAlt i = true then -1 / 180
      else if (z0 r a 9 (i - 1) = 4 ∧ z0 r a 9 i = 4) ∨ (z0 r a 9 (i - 1) = 7 ∧ z0 r a 9 i ≠ 4) ∨ (z0 r a 9 (i - 1) ≠ 4 ∧ z0 r a 9 i = 7) then 7 / 90
      else if z0 r a 9 (i - 1) = 4 ∨ z0 r a 9 i = 4 then 23 / 1260
      else 0) ≤ y0 r (z5 r a 9 i) := fun i => by
   unfold y0; linarith [hdir_bound i, v7 r (z5 r a 9 i)]
 have hall : ∀ i : ZMod 9, -1 / 180 ≤ y0 r (z5 r a 9 i) := by
   intro i; have hb := hbound i; split_ifs at hb <;> linarith
 by_cases hbig : ∃ i0 : ZMod 9, isAlt i0 = false ∧
     ((z0 r a 9 (i0 - 1) = 4 ∧ z0 r a 9 i0 = 4) ∨ (z0 r a 9 (i0 - 1) = 7 ∧ z0 r a 9 i0 ≠ 4) ∨ (z0 r a 9 (i0 - 1) ≠ 4 ∧ z0 r a 9 i0 = 7))
 · obtain ⟨i0, hf0, hcond⟩ := hbig
   have hi0 : 7 / 90 ≤ y0 r (z5 r a 9 i0) := by
     have hb := hbound i0; rw [if_neg (by simp [hf0]), if_pos hcond] at hb; exact hb
   have hsum : ∑ i : ZMod 9, y0 r (z5 r a 9 i) =
       y0 r (z5 r a 9 i0) + ∑ i ∈ univ.erase i0, y0 r (z5 r a 9 i) :=
     (Finset.add_sum_erase _ _ (mem_univ i0)).symm
   rw [hsum]
   have hrest : (8 : ℚ) * (-1 / 180) ≤ ∑ i ∈ univ.erase i0, y0 r (z5 r a 9 i) := by
     have h1 := sum_le_sum (fun i (_ : i ∈ univ.erase i0) => hall i)
     rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
       nsmul_eq_mul] at h1
     norm_num at h1 ⊢; linarith
   linarith
 ·
   have h7_sides : ∀ i : ZMod 9, z0 r a 9 i = 7 → z0 r a 9 (i - 1) = 4 ∧ z0 r a 9 (i + 1) = 4 := by
     intro i h7
     constructor
     · by_contra hne
       have hf0 : isAlt i = false := by simp [isAlt, hne, h7]
       exact hbig ⟨i, hf0, Or.inr (Or.inr ⟨hne, h7⟩)⟩
     · by_contra hne
       have hf0 : isAlt (i + 1) = false := by simp [isAlt, hne, h7, add_sub_cancel_right]
       exact hbig ⟨i + 1, hf0, Or.inr (Or.inl ⟨by rw [add_sub_cancel_right]; exact h7, hne⟩)⟩
   have hno44 : ∀ i : ZMod 9, ¬ (z0 r a 9 (i - 1) = 4 ∧ z0 r a 9 i = 4) := by
     intro i ⟨h1, h2⟩
     exact hbig ⟨i, by simp [isAlt, h1, h2], Or.inl ⟨h1, h2⟩⟩
   have hAt : ∃ i, isAlt i = true := by
     obtain ⟨i0, hi0⟩ := hex; refine ⟨i0, ?_⟩
     by_contra h; have hb := hdir_bound i0; rw [if_neg h] at hb; split_ifs at hb <;> linarith
   have hAf : ∃ i, isAlt i = false := by
     obtain ⟨j0, hj0⟩ := m5 (by decide : 9 % 2 = 1) (fun i : ZMod 9 => decide (z0 r a 9 i = 4))
     refine ⟨j0 + 1, ?_⟩
     by_cases h4 : z0 r a 9 j0 = 4
     · have h4' : z0 r a 9 (j0 + 1) = 4 := by simpa [h4] using hj0.symm
       simp [isAlt, h4, h4']
     · have h4' : z0 r a 9 (j0 + 1) ≠ 4 := by simpa [h4] using hj0.symm
       simp [isAlt, h4, h4']
   obtain ⟨⟨i1, hi1t, hi1f⟩, ⟨i2, hi2f, hi2t⟩⟩ := g7 isAlt hAt hAf
   have hs_i1 : z0 r a 9 i1 = 4 := by
     have ht : (z0 r a 9 (i1 - 1) = 4 ∧ z0 r a 9 i1 = 7) ∨ (z0 r a 9 (i1 - 1) = 7 ∧ z0 r a 9 i1 = 4) := by simpa [isAlt] using hi1t
     rcases ht with ⟨_, h7⟩ | ⟨_, h4⟩
     · exfalso; have h4' := (h7_sides i1 h7).2
       have : isAlt (i1 + 1) = true := by simp [isAlt, h7, h4']
       rw [this] at hi1f; exact Bool.noConfusion hi1f
     · exact h4
   have hs_i2 : z0 r a 9 i2 = 4 := by
     have ht : (z0 r a 9 (i2 + 1 - 1) = 4 ∧ z0 r a 9 (i2 + 1) = 7) ∨ (z0 r a 9 (i2 + 1 - 1) = 7 ∧ z0 r a 9 (i2 + 1) = 4) := by
       simpa [isAlt] using hi2t
     rw [add_sub_cancel_right] at ht
     rcases ht with ⟨h4, _⟩ | ⟨h7, _⟩
     · exact h4
     · exfalso; have h4' := (h7_sides i2 h7).1
       have : isAlt i2 = true := by simp [isAlt, h7, h4']
       rw [this] at hi2f; exact Bool.noConfusion hi2f
   have hne_i12 : i1 + 1 ≠ i2 := by
     intro heq
     have : z0 r a 9 (i2 - 1) = 4 := by rw [← heq, add_sub_cancel_right]; exact hs_i1
     exact hno44 i2 ⟨this, hs_i2⟩
   have hv1 : 23 / 1260 ≤ y0 r (z5 r a 9 (i1 + 1)) := by
     have hb := hbound (i1 + 1)
     rw [if_neg (by simp [hi1f])] at hb
     have hnb : ¬ ((z0 r a 9 (i1 + 1 - 1) = 4 ∧ z0 r a 9 (i1 + 1) = 4) ∨ (z0 r a 9 (i1 + 1 - 1) = 7 ∧ z0 r a 9 (i1 + 1) ≠ 4) ∨
         (z0 r a 9 (i1 + 1 - 1) ≠ 4 ∧ z0 r a 9 (i1 + 1) = 7)) :=
       fun h => hbig ⟨i1 + 1, hi1f, h⟩
     rw [if_neg hnb, if_pos (Or.inl (by rw [add_sub_cancel_right]; exact hs_i1))] at hb; exact hb
   have hv2 : 23 / 1260 ≤ y0 r (z5 r a 9 i2) := by
     have hb := hbound i2
     rw [if_neg (by simp [hi2f])] at hb
     have hnb : ¬ ((z0 r a 9 (i2 - 1) = 4 ∧ z0 r a 9 i2 = 4) ∨ (z0 r a 9 (i2 - 1) = 7 ∧ z0 r a 9 i2 ≠ 4) ∨
         (z0 r a 9 (i2 - 1) ≠ 4 ∧ z0 r a 9 i2 = 7)) :=
       fun h => hbig ⟨i2, hi2f, h⟩
     rw [if_neg hnb, if_pos (Or.inr hs_i2)] at hb; exact hb
   let N := univ.filter (fun i : ZMod 9 => isAlt i = true)
   have hN_even : Even N.card := by
     let N1 := univ.filter (fun i : ZMod 9 => z0 r a 9 i = 7)
     let N2 := univ.filter (fun i : ZMod 9 => z0 r a 9 (i - 1) = 7)
     have hdisj : Disjoint N1 N2 := by
       rw [disjoint_left]; intro i hi1 hi2
       have h1 : z0 r a 9 i = 7 := (mem_filter.mp hi1).2
       have h2 : z0 r a 9 (i - 1) = 7 := (mem_filter.mp hi2).2
       have := (h7_sides i h1).1; omega
     have hunion : N = N1 ∪ N2 := by
       ext i; simp only [N, N1, N2, isAlt, mem_union, mem_filter, mem_univ,
         true_and, decide_eq_true_eq]
       constructor
       · rintro (⟨_, h7⟩ | ⟨h7, _⟩)
         · left; exact h7
         · right; exact h7
       · rintro (h7 | h7)
         · left; exact ⟨(h7_sides i h7).1, h7⟩
         · right; exact ⟨h7, by simpa [sub_add_cancel] using (h7_sides (i - 1) h7).2⟩
     have hcard_eq : N1.card = N2.card := by
       apply card_bij (fun i _ => i + 1)
       · intro i hi; exact mem_filter.mpr ⟨mem_univ _, by rw [add_sub_cancel_right]; exact (mem_filter.mp hi).2⟩
       · intro i _ j _ h; linear_combination h
       · intro j hj; exact ⟨j - 1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, sub_add_cancel j 1⟩
     rw [hunion, card_union_of_disjoint hdisj, ← hcard_eq]
     exact ⟨N1.card, rfl⟩
   have hN_sub : N ⊆ (univ.erase (i1 + 1)).erase i2 := by
     intro i hi
     have hit : isAlt i = true := (mem_filter.mp hi).2
     apply mem_erase.mpr; refine ⟨?_, mem_erase.mpr ⟨?_, mem_univ i⟩⟩
     · intro he; subst he; rw [hi2f] at hit; exact Bool.noConfusion hit
     · intro he; subst he; rw [hi1f] at hit; exact Bool.noConfusion hit
   have hN_le7 : N.card ≤ 7 := by
     have h1 := card_le_card hN_sub
     rw [card_erase_of_mem (mem_erase.mpr ⟨hne_i12.symm, mem_univ _⟩),
       card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at h1
     exact h1
   have hN_le6 : N.card ≤ 6 := by obtain ⟨m, hm⟩ := hN_even; omega
   have hlow : ∀ i : ZMod 9,
       (if i = i1 + 1 ∨ i = i2 then (23 / 1260 : ℚ)
        else if i ∈ N then -1 / 180
        else 0) ≤ y0 r (z5 r a 9 i) := by
     intro i
     split_ifs with h12 hN
     · rcases h12 with rfl | rfl; exact hv1; exact hv2
     · exact hall i
     · have hf0 : isAlt i = false := by
         by_contra ht; apply hN; apply mem_filter.mpr; refine ⟨mem_univ i, ?_⟩
         cases h : isAlt i <;> simp_all
       have hb := hbound i; rw [if_neg (by simp [hf0])] at hb; split_ifs at hb <;> linarith
   have hsum_le := sum_le_sum (fun i (_ : i ∈ (univ : Finset (ZMod 9))) => hlow i)
   have heval : (∑ i : ZMod 9, if i = i1 + 1 ∨ i = i2 then (23 / 1260 : ℚ)
       else if i ∈ N then -1 / 180 else 0) = 2 * (23 / 1260) + (N.card : ℚ) * (-1 / 180) := by
     have hdisj : Disjoint ({i1 + 1, i2} : Finset (ZMod 9)) N := by
       rw [disjoint_left]; intro i hi hni
       have hmem := hN_sub hni
       simp only [mem_insert, mem_singleton] at hi
       rcases hi with rfl | rfl
       · exact (mem_erase.mp (mem_erase.mp hmem).2).1 rfl
       · exact (mem_erase.mp hmem).1 rfl
     have hrew : ∀ i : ZMod 9,
         (if i = i1 + 1 ∨ i = i2 then (23 / 1260 : ℚ) else if i ∈ N then -1 / 180 else 0) =
         (if i ∈ ({i1 + 1, i2} : Finset (ZMod 9)) then (23 / 1260 : ℚ) else 0) +
         (if i ∈ N then (-1 / 180 : ℚ) else 0) := by
       intro i
       by_cases h1 : i ∈ ({i1 + 1, i2} : Finset (ZMod 9))
       · have hnotN : i ∉ N := disjoint_left.mp hdisj h1
         have h1' : i = i1 + 1 ∨ i = i2 := by simpa using h1
         simp [h1, h1', hnotN]
       · have h1' : ¬ (i = i1 + 1 ∨ i = i2) := by simpa using h1
         simp [h1, h1']
     simp_rw [hrew, sum_add_distrib, ← Finset.sum_filter]
     have hf1 : univ.filter (fun i : ZMod 9 => i ∈ ({i1 + 1, i2} : Finset (ZMod 9))) = {i1 + 1, i2} := by ext i; simp
     have hf2 : univ.filter (fun i : ZMod 9 => i ∈ N) = N := by ext i; simp
     rw [hf1, hf2, sum_const, sum_const, Finset.card_pair hne_i12, nsmul_eq_mul, nsmul_eq_mul]
     norm_num
   rw [heval] at hsum_le
   have hNq : (N.card : ℚ) ≤ 6 := by exact_mod_cast hN_le6
   linarith
private lemma i8 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11])
   (a : G.Dart) (hka : Fz r a = 5) (i : ZMod 5) :
   let isBig : ℕ → Bool := fun x => x == 17 || x == 18 || x == 19
   let isAlt : ZMod 5 → Bool := fun j =>
     decide ((z0 r a 5 (j - 1) = 4 ∧ isBig (z0 r a 5 j) = true) ∨
             (isBig (z0 r a 5 (j - 1)) = true ∧ z0 r a 5 j = 4))
   (if isAlt i = true then -11 / 2128
    else if (z0 r a 5 (i - 1) = 4 ∧ z0 r a 5 i = 4) ∨
            (isBig (z0 r a 5 (i - 1)) = true ∧ z0 r a 5 i ≠ 4) ∨
            (z0 r a 5 (i - 1) ≠ 4 ∧ isBig (z0 r a 5 i) = true) then 1 / 42
    else 0) ≤ y5 r (z5 r a 5 i) := by
 intro isBig isAlt
 have hdeg3_of_big : ∀ i : ZMod 5, isBig (z0 r a 5 (i - 1)) = true ∨ isBig (z0 r a 5 i) = true →
     Nat.card (G.neighborSet (z5 r a 5 i).fst) = 3 ∧
     (k8 r (z5 r a 5 i).fst).Perm [z0 r a 5 (i - 1), z0 r a 5 i, 5] ∧
     z4 (k8 r (z5 r a 5 i).fst) = -1 / 2 + (z0 r a 5 (i - 1) : ℚ)⁻¹ + (z0 r a 5 i : ℚ)⁻¹ + (5 : ℚ)⁻¹ := by
   intro i hbig
   have hsides := v9 r a 5 hka (by omega) i
   have hpos : 0 < z4 (k8 r (z5 r a 5 i).fst) := by rw [← z8]; exact hk _
   have hge17 : 17 ≤ z0 r a 5 (i - 1) ∨ 17 ≤ z0 r a 5 i := by
     rcases hbig with h | h <;> (simp only [isBig, Bool.or_eq_true, beq_iff_eq] at h; omega)
   rcases v5 r hr hmin hf hmax hk (z5 r a 5 i) with ⟨h3, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
   · rw [hsides.1, hsides.2.1, hsides.2.2] at hp
     have hp' := hp.trans u4.1
     exact ⟨h3, hp', by rw [y9 hp']; unfold z4; simp; ring⟩
   · exfalso; rw [hsides.1, hsides.2.1, hsides.2.2] at hp
     rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
     have hx := z1 (by omega : 0 < 3) (hf (r (r (z5 r a 5 i))))
     rcases hge17 with h | h
     · have h1 := z1 (by omega : 0 < 17) h
       have h2 := z1 (by omega : 0 < 3) (q3 r hf a 5 i); norm_num at h1 h2 hx; linarith
     · have h1 := z1 (by omega : 0 < 17) h
       have h2 := z1 (by omega : 0 < 3) (q3 r hf a 5 (i - 1)); norm_num at h1 h2 hx; linarith
   · exfalso; rw [hsides.1, hsides.2.1, hsides.2.2] at hp
     rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
     have hx := z1 (by omega : 0 < 3) (hf (r (r (z5 r a 5 i))))
     have hy := z1 (by omega : 0 < 3) (hf (r (r (r (z5 r a 5 i)))))
     rcases hge17 with h | h
     · have h1 := z1 (by omega : 0 < 17) h
       have h2 := z1 (by omega : 0 < 3) (q3 r hf a 5 i); norm_num at h1 h2 hx hy; linarith
     · have h1 := z1 (by omega : 0 < 17) h
       have h2 := z1 (by omega : 0 < 3) (q3 r hf a 5 (i - 1)); norm_num at h1 h2 hx hy; linarith
 unfold y5; rw [w0 hka i]
 set L := k8 r (z5 r a 5 i).fst
 have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a 5 i).fst
 have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
   rw [v6]; have := hmin (z5 r a 5 i).fst; have := k7 r hf hk (z5 r a 5 i).fst; omega
 have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
   obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hf d
 have hle : ∀ x ∈ L, x ≤ 105 := fun x hx => by
   obtain ⟨d, _, rfl⟩ := (v4 r _ x).mp hx; exact hmax d
 have hpos : 0 < z4 L := by rw [← z8]; exact hk _
 have hsides := v9 r a 5 hka (by omega) i
 by_cases hbig : isBig (z0 r a 5 (i - 1)) = true ∨ isBig (z0 r a 5 i) = true
 · obtain ⟨_, hp, hcv⟩ := hdeg3_of_big i hbig
   rw [hcv] at hpos
   have h1_3 : 3 ≤ z0 r a 5 (i - 1) := hf _; have h2_3 : 3 ≤ z0 r a 5 i := hf _
   rcases hbig with hb1 | hb2
   · have h1_cases : z0 r a 5 (i - 1) = 17 ∨ z0 r a 5 (i - 1) = 18 ∨ z0 r a 5 (i - 1) = 19 := by
       simp only [isBig, Bool.or_eq_true, beq_iff_eq] at hb1; omega
     have h2_le4 : z0 r a 5 i ≤ 4 := by
       by_contra h; have h5 : 5 ≤ z0 r a 5 i := by omega
       have ha := z1 (by omega : 0 < 5) h5
       have hb := z1 (by omega : 0 < 17) (by omega : 17 ≤ z0 r a 5 (i - 1)); norm_num at ha hb; linarith
     have h2_34 : z0 r a 5 i = 3 ∨ z0 r a 5 i = 4 := by omega
     rcases h1_cases with h1 | h1 | h1 <;> rcases h2_34 with h2 | h2
     · have hL : L = [3, 5, 17] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.1)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inl ⟨hb1, by omega⟩)), hL]
       unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 17] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.1)
       rw [if_pos (by simp [isAlt, hb1, h2]), hL]; unfold y6 u5 z4; norm_num
     · have hL : L = [3, 5, 18] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.1)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inl ⟨hb1, by omega⟩)), hL]
       unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 18] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.1)
       rw [if_pos (by simp [isAlt, hb1, h2]), hL]; unfold y6 u5 z4; norm_num
     · have hL : L = [3, 5, 19] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.1)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inl ⟨hb1, by omega⟩)), hL]
       unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 19] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.1)
       rw [if_pos (by simp [isAlt, hb1, h2]), hL]; unfold y6 u5 z4; norm_num
   · have h2_cases : z0 r a 5 i = 17 ∨ z0 r a 5 i = 18 ∨ z0 r a 5 i = 19 := by
       simp only [isBig, Bool.or_eq_true, beq_iff_eq] at hb2; omega
     have h1_le4 : z0 r a 5 (i - 1) ≤ 4 := by
       by_contra h; have h5 : 5 ≤ z0 r a 5 (i - 1) := by omega
       have ha := z1 (by omega : 0 < 5) h5
       have hb := z1 (by omega : 0 < 17) (by omega : 17 ≤ z0 r a 5 i); norm_num at ha hb; linarith
     have h1_34 : z0 r a 5 (i - 1) = 3 ∨ z0 r a 5 (i - 1) = 4 := by omega
     rcases h2_cases with h2 | h2 | h2 <;> rcases h1_34 with h1 | h1
     · have hL : L = [3, 5, 17] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.1)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inr ⟨by omega, hb2⟩)), hL]
       unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 17] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.1)
       rw [if_pos (by simp [isAlt, h1, hb2]), hL]; unfold y6 u5 z4; norm_num
     · have hL : L = [3, 5, 18] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.1)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inr ⟨by omega, hb2⟩)), hL]
       unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 18] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.1)
       rw [if_pos (by simp [isAlt, h1, hb2]), hL]; unfold y6 u5 z4; norm_num
     · have hL : L = [3, 5, 19] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.1)
       rw [if_neg (by simp [isAlt, h1, h2]), if_pos (Or.inr (Or.inr ⟨by omega, hb2⟩)), hL]
       unfold y6 u5 z4; norm_num [k2, inL, u3]
     · have hL : L = [4, 5, 19] := z3 hLs (by decide)
         (by rw [h1, h2] at hp; exact hp.trans u4.2.2.2.1)
       rw [if_pos (by simp [isAlt, h1, hb2]), hL]; unfold y6 u5 z4; norm_num
 · push Not at hbig
   rw [if_neg (by simp [isAlt, hbig.1, hbig.2])]
   by_cases h44 : z0 r a 5 (i - 1) = 4 ∧ z0 r a 5 i = 4
   · rw [if_pos (Or.inl h44)]
     rcases v5 r hr hmin hf hmax hk (z5 r a 5 i) with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
     · rw [hsides.1, hsides.2.1, hsides.2.2, h44.1, h44.2] at hp
       have hL : L = [4, 4, 5] := z3 hLs (by decide) (hp.trans u4.1)
       rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · rw [hsides.1, hsides.2.1, hsides.2.2, h44.1, h44.2] at hp
       set x := Fz r (r (r (z5 r a 5 i)))
       have hx3 : 3 ≤ x := hf _
       rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
       have hx_eq3 : x = 3 := by
         by_contra h; have h4' : 4 ≤ x := by omega
         have ha := z1 (by omega : 0 < 4) h4'; norm_num at ha; linarith
       have hL : L = [3, 4, 4, 5] := z3 hLs (by decide)
         (by rw [hx_eq3] at hp
             exact hp.trans ((List.Perm.swap 4 5 [3, 4]).trans
               ((List.Perm.cons 4 (List.Perm.swap 3 5 [4])).trans
                 ((List.Perm.cons 4 (List.Perm.cons 3 (List.Perm.swap 4 5 []))).trans
                   (List.Perm.swap 3 4 [4, 5])))))
       rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · exfalso; rw [hsides.1, hsides.2.1, hsides.2.2, h44.1, h44.2] at hp
       rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
       have ha := z1 (by omega : 0 < 3) (hf (r (r (z5 r a 5 i))))
       have hb := z1 (by omega : 0 < 3) (hf (r (r (r (z5 r a 5 i)))))
       norm_num at ha hb; linarith
   · rw [if_neg (by tauto)]
     by_cases hdef : z4 L < 1 / 105
     · obtain ⟨a1, b1, c1, hL, hcas⟩ := m3 hLs hlen hge hle (hno11 _) hpos hdef
       have h5m : 5 ∈ L := (v4 r _ 5).mpr ⟨z5 r a 5 i, rfl, hsides.1⟩
       rw [hL] at h5m ⊢
       rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
           ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
           ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
       · simp at h5m; omega
       · simp at h5m; omega
       · subst hc; simp at h5m
       · subst hc; simp at h5m
       · simp at h5m
       · subst hc; simp at h5m
       · subst hc; simp at h5m
       · exfalso; subst hc
         rcases v5 r hr hmin hf hmax hk (z5 r a 5 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
         · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
           have h17m : 17 ∈ [5, z0 r a 5 i, z0 r a 5 (i - 1)] := hp.mem_iff.mp (by simp)
           simp only [mem_cons, not_mem_nil, or_false] at h17m
           rcases h17m with h | h | h
           · omega
           · exact hbig.2 (by simp [isBig, h])
           · exact hbig.1 (by simp [isBig, h])
         · have : L.length = 4 := by rw [v6]; exact h4
           rw [hL] at this; simp at this
         · have : L.length = 5 := by rw [v6]; exact h5
           rw [hL] at this; simp at this
       · exfalso; subst hc
         rcases v5 r hr hmin hf hmax hk (z5 r a 5 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
         · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
           have h18m : 18 ∈ [5, z0 r a 5 i, z0 r a 5 (i - 1)] := hp.mem_iff.mp (by simp)
           simp only [mem_cons, not_mem_nil, or_false] at h18m
           rcases h18m with h | h | h
           · omega
           · exact hbig.2 (by simp [isBig, h])
           · exact hbig.1 (by simp [isBig, h])
         · have : L.length = 4 := by rw [v6]; exact h4
           rw [hL] at this; simp at this
         · have : L.length = 5 := by rw [v6]; exact h5
           rw [hL] at this; simp at this
       · exfalso; subst hc
         rcases v5 r hr hmin hf hmax hk (z5 r a 5 i) with ⟨_, hp⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
         · change L.Perm _ at hp; rw [hsides.1, hsides.2.1, hsides.2.2, hL] at hp
           have h19m : 19 ∈ [5, z0 r a 5 i, z0 r a 5 (i - 1)] := hp.mem_iff.mp (by simp)
           simp only [mem_cons, not_mem_nil, or_false] at h19m
           rcases h19m with h | h | h
           · omega
           · exact hbig.2 (by simp [isBig, h])
           · exact hbig.1 (by simp [isBig, h])
         · have : L.length = 4 := by rw [v6]; exact h4
           rw [hL] at this; simp at this
         · have : L.length = 5 := by rw [v6]; exact h5
           rw [hL] at this; simp at this
       · simp at h5m
       · simp at h5m
     · exact j7 (by linarith) 5
private lemma Y5 [DecidableRel G.Adj] (r : EP G.Dart)
   (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
   (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
   (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
   (hk : ∀ v, 0 < Kv r v)
   (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11])
   (a : G.Dart) (hka : Fz r a = 5)
   (hex : ∃ i0 : ZMod 5, y5 r (z5 r a 5 i0) < 0) :
   0 < k9 r a := by
 classical
 rw [u9 r a 5 hka (by omega)]
 let isBig : ℕ → Bool := fun x => x == 17 || x == 18 || x == 19
 let isAlt : ZMod 5 → Bool := fun i =>
   decide ((z0 r a 5 (i - 1) = 4 ∧ isBig (z0 r a 5 i) = true) ∨ (isBig (z0 r a 5 (i - 1)) = true ∧ z0 r a 5 i = 4))
 have hdir_bound : ∀ i : ZMod 5,
     (if isAlt i = true then -11 / 2128
      else if (z0 r a 5 (i - 1) = 4 ∧ z0 r a 5 i = 4) ∨ (isBig (z0 r a 5 (i - 1)) = true ∧ z0 r a 5 i ≠ 4) ∨
              (z0 r a 5 (i - 1) ≠ 4 ∧ isBig (z0 r a 5 i) = true) then 1 / 42
      else 0) ≤ y5 r (z5 r a 5 i) :=
   i8 r hr hmin hf hmax hk hno11 a hka
 have hbound : ∀ i : ZMod 5,
     (if isAlt i = true then -11 / 2128
      else if (z0 r a 5 (i - 1) = 4 ∧ z0 r a 5 i = 4) ∨ (isBig (z0 r a 5 (i - 1)) = true ∧ z0 r a 5 i ≠ 4) ∨
              (z0 r a 5 (i - 1) ≠ 4 ∧ isBig (z0 r a 5 i) = true) then 1 / 42
      else 0) ≤ y0 r (z5 r a 5 i) := fun i => by
   unfold y0; linarith [hdir_bound i, v7 r (z5 r a 5 i)]
 have hall : ∀ i : ZMod 5, -11 / 2128 ≤ y0 r (z5 r a 5 i) := by
   intro i; have hb := hbound i; split_ifs at hb <;> linarith
 by_cases hgood : ∃ i0 : ZMod 5, isAlt i0 = false ∧
     ((z0 r a 5 (i0 - 1) = 4 ∧ z0 r a 5 i0 = 4) ∨ (isBig (z0 r a 5 (i0 - 1)) = true ∧ z0 r a 5 i0 ≠ 4) ∨
      (z0 r a 5 (i0 - 1) ≠ 4 ∧ isBig (z0 r a 5 i0) = true))
 · obtain ⟨i0, hf0, hc0⟩ := hgood
   have hi0 : 1 / 42 ≤ y0 r (z5 r a 5 i0) := by
     have hb := hbound i0; rw [if_neg (by simp [hf0]), if_pos hc0] at hb; exact hb
   have hsum : ∑ i : ZMod 5, y0 r (z5 r a 5 i) =
       y0 r (z5 r a 5 i0) + ∑ i ∈ univ.erase i0, y0 r (z5 r a 5 i) :=
     (Finset.add_sum_erase _ _ (mem_univ i0)).symm
   rw [hsum]
   have hrest : (4 : ℚ) * (-11 / 2128) ≤ ∑ i ∈ univ.erase i0, y0 r (z5 r a 5 i) := by
     have h1 := sum_le_sum (fun i (_ : i ∈ univ.erase i0) => hall i)
     rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
       nsmul_eq_mul] at h1
     norm_num at h1 ⊢; linarith
   linarith
 · have hb4 : isBig 4 = false := by decide
   have hbig_ne4 : ∀ x, isBig x = true → x ≠ 4 := fun x h he => by subst he; simp [hb4] at h
   have hbig_sides : ∀ i : ZMod 5, isBig (z0 r a 5 i) = true → z0 r a 5 (i - 1) = 4 ∧ z0 r a 5 (i + 1) = 4 := by
     intro i hb
     have hne4 := hbig_ne4 _ hb
     constructor
     · by_contra hne; exact hgood ⟨i, by simp [isAlt, hne, hne4], Or.inr (Or.inr ⟨hne, hb⟩)⟩
     · by_contra hne; exact hgood ⟨i + 1, by simp [isAlt, hne, hne4, add_sub_cancel_right], Or.inr (Or.inl ⟨by rw [add_sub_cancel_right]; exact hb, hne⟩)⟩
   have hno44 : ∀ i : ZMod 5, ¬ (z0 r a 5 (i - 1) = 4 ∧ z0 r a 5 i = 4) := fun i ⟨h1, h2⟩ =>
     hgood ⟨i, by simp [isAlt, h1, h2, hb4], Or.inl ⟨h1, h2⟩⟩
   have hAt : ∃ i, isAlt i = true := by
     obtain ⟨i0, hi0⟩ := hex; refine ⟨i0, ?_⟩
     by_contra h; have hb := hdir_bound i0; rw [if_neg h] at hb; split_ifs at hb <;> linarith
   obtain ⟨j1, hj1⟩ := hAt
   obtain ⟨i0, hi0big⟩ : ∃ i0 : ZMod 5, isBig (z0 r a 5 i0) = true := by
     have ht : (z0 r a 5 (j1 - 1) = 4 ∧ isBig (z0 r a 5 j1) = true) ∨ (isBig (z0 r a 5 (j1 - 1)) = true ∧ z0 r a 5 j1 = 4) := by
       simpa [isAlt] using hj1
     rcases ht with ⟨_, h⟩ | ⟨h, _⟩; exact ⟨j1, h⟩; exact ⟨j1 - 1, h⟩
   have hsm1 : z0 r a 5 (i0 - 1) = 4 := (hbig_sides i0 hi0big).1
   have hsp1 : z0 r a 5 (i0 + 1) = 4 := (hbig_sides i0 hi0big).2
   have hm1_eq : i0 + 4 = i0 - 1 := by
     have : (4 : ZMod 5) = -1 := by decide
     rw [this]; ring
   have hsp2_ne4 : z0 r a 5 (i0 + 2) ≠ 4 := fun h => hno44 (i0 + 2) ⟨by rw [show i0 + 2 - 1 = i0 + 1 by ring]; exact hsp1, h⟩
   have hsp3_ne4 : z0 r a 5 (i0 + 3) ≠ 4 := fun h => hno44 (i0 + 4) ⟨by rw [show i0 + 4 - 1 = i0 + 3 by ring]; exact h, by rw [hm1_eq]; exact hsm1⟩
   have hsp2_nb : isBig (z0 r a 5 (i0 + 2)) ≠ true := fun h => hsp3_ne4 (by rw [show i0 + 3 = i0 + 2 + 1 by ring]; exact (hbig_sides (i0 + 2) h).2)
   have hsp3_nb : isBig (z0 r a 5 (i0 + 3)) ≠ true := fun h => hsp2_ne4 (by rw [show i0 + 2 = i0 + 3 - 1 by ring]; exact (hbig_sides (i0 + 3) h).1)
   have h5sum : ∑ i : ZMod 5, y0 r (z5 r a 5 i) =
       y0 r (z5 r a 5 i0) + y0 r (z5 r a 5 (i0 + 1)) +
       y0 r (z5 r a 5 (i0 + 2)) + y0 r (z5 r a 5 (i0 + 3)) +
       y0 r (z5 r a 5 (i0 + 4)) := by
     have heq : ∑ i : ZMod 5, y0 r (z5 r a 5 i) =
         ∑ t : ZMod 5, y0 r (z5 r a 5 (i0 + t)) :=
       (Equiv.sum_comp (Equiv.addLeft i0) (fun i => y0 r (z5 r a 5 i))).symm
     have hu : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
     rw [heq, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
       Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_zero]
     ring
   rw [h5sum]
   have hnn_2 : 0 ≤ y0 r (z5 r a 5 (i0 + 2)) := by
     have hb := hbound (i0 + 2)
     have hna : isAlt (i0 + 2) = false := by
       simp [isAlt, show i0 + 2 - 1 = i0 + 1 by ring, hsp1, hb4, Bool.eq_false_iff.mpr hsp2_nb, hsp2_ne4]
     rw [if_neg (by simp [hna])] at hb; split_ifs at hb <;> linarith
   have hnn_3 : 0 ≤ y0 r (z5 r a 5 (i0 + 3)) := by
     have hb := hbound (i0 + 3)
     have hna : isAlt (i0 + 3) = false := by
       simp [isAlt, show i0 + 3 - 1 = i0 + 2 by ring, hsp2_ne4, Bool.eq_false_iff.mpr hsp2_nb, hsp3_ne4, Bool.eq_false_iff.mpr hsp3_nb]
     rw [if_neg (by simp [hna])] at hb; split_ifs at hb <;> linarith
   have hnn_4 : 0 ≤ y0 r (z5 r a 5 (i0 + 4)) := by
     have hb := hbound (i0 + 4)
     have hna : isAlt (i0 + 4) = false := by
       have h1 : i0 + 4 - 1 = i0 + 3 := by ring
       unfold isAlt
       rw [h1, hm1_eq, hsm1, hb4, Bool.eq_false_iff.mpr hsp3_nb]
       simp [hsp3_ne4]
     rw [if_neg (by simp [hna])] at hb; split_ifs at hb <;> linarith
   have h4x_ge : ∀ j : ZMod 5, (z0 r a 5 (j - 1) = 4 ∧ z0 r a 5 j ≤ 8 ∧ z0 r a 5 j ≠ 4) ∨ (z0 r a 5 j = 4 ∧ z0 r a 5 (j - 1) ≤ 8 ∧ z0 r a 5 (j - 1) ≠ 4) →
       1 / 42 ≤ y0 r (z5 r a 5 j) := by
     intro j hj
     have hin := v7 r (z5 r a 5 j)
     unfold y0
     suffices h : 1 / 42 ≤ y5 r (z5 r a 5 j) by linarith
     unfold y5; rw [w0 hka j]
     set L := k8 r (z5 r a 5 j).fst
     have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a 5 j).fst
     have hpos : 0 < z4 L := by rw [← z8]; exact hk _
     have hsides := v9 r a 5 hka (by omega) j
     have h1_3 : 3 ≤ z0 r a 5 (j - 1) := hf _; have h2_3 : 3 ≤ z0 r a 5 j := hf _
     rcases v5 r hr hmin hf hmax hk (z5 r a 5 j) with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
     · rw [hsides.1, hsides.2.1, hsides.2.2] at hp
       have hp' := hp.trans u4.1
       rcases hj with ⟨h4, hx8, hxne4⟩ | ⟨h4, hx8, hxne4⟩
       · have hx_cases : z0 r a 5 j = 3 ∨ z0 r a 5 j = 5 ∨ z0 r a 5 j = 6 ∨ z0 r a 5 j = 7 ∨ z0 r a 5 j = 8 := by omega
         rcases hx_cases with hx | hx | hx | hx | hx
         · have hL : L = [3, 4, 5] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans u4.2.2.2.2)
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
         · have hL : L = [4, 5, 5] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp')
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
         · have hL : L = [4, 5, 6] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans u4.2.2.2.1)
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
         · have hL : L = [4, 5, 7] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans u4.2.2.2.1)
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
         · have hL : L = [4, 5, 8] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans u4.2.2.2.1)
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
       · have hx_cases : z0 r a 5 (j - 1) = 3 ∨ z0 r a 5 (j - 1) = 5 ∨ z0 r a 5 (j - 1) = 6 ∨ z0 r a 5 (j - 1) = 7 ∨ z0 r a 5 (j - 1) = 8 := by omega
         rcases hx_cases with hx | hx | hx | hx | hx
         · have hL : L = [3, 4, 5] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp')
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
         · have hL : L = [4, 5, 5] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans u4.2.2.2.2)
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
         · have hL : L = [4, 5, 6] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans u4.2.1)
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
         · have hL : L = [4, 5, 7] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans u4.2.1)
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
         · have hL : L = [4, 5, 8] := z3 hLs (by decide) (by rw [h4, hx] at hp'; exact hp'.trans u4.2.1)
           rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     ·
       rw [hsides.1, hsides.2.1, hsides.2.2] at hp
       set y := Fz r (r (r (z5 r a 5 j)))
       have hy3 : 3 ≤ y := hf _
       rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
       have hsum_le : (z0 r a 5 (j - 1) = 4 ∧ z0 r a 5 j = 3 ∧ (y = 3 ∨ y = 4)) ∨
           (z0 r a 5 j = 4 ∧ z0 r a 5 (j - 1) = 3 ∧ (y = 3 ∨ y = 4)) := by
         rcases hj with ⟨h4, _, hxne4⟩ | ⟨h4, _, hxne4⟩
         · rw [h4] at hpos
           have h2_eq3 : z0 r a 5 j = 3 := by
             by_contra h; have h5 : 5 ≤ z0 r a 5 j := by omega
             have ha := z1 (by omega : 0 < 5) h5
             have hb := z1 (by omega : 0 < 3) hy3; norm_num at ha hb; linarith
           have hy_le4 : y ≤ 4 := by
             by_contra h; have h5 : 5 ≤ y := by omega
             rw [h2_eq3] at hpos
             have ha := z1 (by omega : 0 < 5) h5; norm_num at ha; linarith
           left; exact ⟨h4, h2_eq3, by omega⟩
         · rw [h4] at hpos
           have h1_eq3 : z0 r a 5 (j - 1) = 3 := by
             by_contra h; have h5 : 5 ≤ z0 r a 5 (j - 1) := by omega
             have ha := z1 (by omega : 0 < 5) h5
             have hb := z1 (by omega : 0 < 3) hy3; norm_num at ha hb; linarith
           have hy_le4 : y ≤ 4 := by
             by_contra h; have h5 : 5 ≤ y := by omega
             rw [h1_eq3] at hpos
             have ha := z1 (by omega : 0 < 5) h5; norm_num at ha; linarith
           right; exact ⟨h4, h1_eq3, by omega⟩
       rcases hsum_le with ⟨h4, h3, hy | hy⟩ | ⟨h4, h3, hy | hy⟩
       · have hL : L = [3, 3, 4, 5] := z3 hLs (by decide)
           (by rw [h4, h3, hy] at hp
               exact hp.trans ((List.Perm.swap 3 5 [3, 4]).trans
                 ((List.Perm.cons 3 (List.Perm.swap 3 5 [4])).trans
                   (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 4 5 []))))))
         rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
       · have hL : L = [3, 4, 4, 5] := z3 hLs (by decide)
           (by rw [h4, h3, hy] at hp
               exact hp.trans ((List.Perm.swap 3 5 [4, 4]).trans
                 ((List.Perm.cons 3 (List.Perm.swap 4 5 [4])).trans
                   (List.Perm.cons 3 (List.Perm.cons 4 (List.Perm.swap 4 5 []))))))
         rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
       · have hL : L = [3, 3, 4, 5] := z3 hLs (by decide)
           (by rw [h4, h3, hy] at hp
               exact hp.trans ((List.Perm.swap 4 5 [3, 3]).trans
                 ((List.Perm.cons 4 (List.Perm.swap 3 5 [3])).trans
                   ((List.Perm.cons 4 (List.Perm.cons 3 (List.Perm.swap 3 5 []))).trans
                     ((List.Perm.swap 3 4 [3, 5]).trans (List.Perm.cons 3 (List.Perm.swap 3 4 [5])))))))
         rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
       · have hL : L = [3, 4, 4, 5] := z3 hLs (by decide)
           (by rw [h4, h3, hy] at hp
               exact hp.trans ((List.Perm.swap 4 5 [4, 3]).trans
                 ((List.Perm.cons 4 (List.Perm.swap 4 5 [3])).trans
                   ((List.Perm.cons 4 (List.Perm.cons 4 (List.Perm.swap 3 5 []))).trans
                     ((List.Perm.cons 4 (List.Perm.swap 3 4 [5])).trans (List.Perm.swap 3 4 [4, 5]))))))
         rw [hL]; unfold y6 u5 z4; norm_num [k2, inL, u3]
     · exfalso; rw [hsides.1, hsides.2.1, hsides.2.2] at hp
       rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
       have ha := z1 (by omega : 0 < 3) (hf (r (r (z5 r a 5 j))))
       have hb := z1 (by omega : 0 < 3) (hf (r (r (r (z5 r a 5 j)))))
       rcases hj with ⟨h4, _, _⟩ | ⟨h4, _, _⟩
       · have hc := z1 (by omega : 0 < 3) h2_3; rw [h4] at hpos; norm_num at ha hb hc; linarith
       · have hc := z1 (by omega : 0 < 3) h1_3; rw [h4] at hpos; norm_num at ha hb hc; linarith
   by_cases hx8 : z0 r a 5 (i0 + 2) ≤ 8
   · have h2 := h4x_ge (i0 + 2) (Or.inl ⟨by rw [show i0 + 2 - 1 = i0 + 1 by ring]; exact hsp1, hx8, hsp2_ne4⟩)
     have h0 := hall i0; have h1 := hall (i0 + 1)
     linarith
   · have hx9 : 9 ≤ z0 r a 5 (i0 + 2) := by omega
     have hy_le5 : z0 r a 5 (i0 + 3) ≤ 5 := by
       by_contra h; have h6 : 6 ≤ z0 r a 5 (i0 + 3) := by omega
       have hsides := v9 r a 5 hka (by omega) (i0 + 3)
       have hpos : 0 < z4 (k8 r (z5 r a 5 (i0 + 3)).fst) := by rw [← z8]; exact hk _
       rcases v5 r hr hmin hf hmax hk (z5 r a 5 (i0 + 3)) with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
       · rw [hsides.1, hsides.2.1, hsides.2.2, show i0 + 3 - 1 = i0 + 2 by ring] at hp
         rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
         have ha := z1 (by omega : 0 < 9) hx9
         have hb := z1 (by omega : 0 < 6) h6; norm_num at ha hb; linarith
       · rw [hsides.1, hsides.2.1, hsides.2.2, show i0 + 3 - 1 = i0 + 2 by ring] at hp
         rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
         have ha := z1 (by omega : 0 < 9) hx9
         have hb := z1 (by omega : 0 < 6) h6
         have hc := z1 (by omega : 0 < 3) (hf (r (r (z5 r a 5 (i0 + 3)))))
         norm_num at ha hb hc; linarith
       · rw [hsides.1, hsides.2.1, hsides.2.2, show i0 + 3 - 1 = i0 + 2 by ring] at hp
         rw [y9 hp] at hpos; unfold z4 at hpos; simp at hpos
         have ha := z1 (by omega : 0 < 9) hx9
         have hb := z1 (by omega : 0 < 6) h6
         have hc := z1 (by omega : 0 < 3) (hf (r (r (z5 r a 5 (i0 + 3)))))
         have hd := z1 (by omega : 0 < 3) (hf (r (r (r (z5 r a 5 (i0 + 3))))))
         norm_num at ha hb hc hd; linarith
     have h4 := h4x_ge (i0 + 4) (Or.inr ⟨by rw [hm1_eq]; exact hsm1,
       by rw [show i0 + 4 - 1 = i0 + 3 by ring]; omega,
       by rw [show i0 + 4 - 1 = i0 + 3 by ring]; exact hsp3_ne4⟩)
     have h0 := hall i0; have h1 := hall (i0 + 1)
     linarith

private lemma Y7 [DecidableRel G.Adj] (r : EP G.Dart)
  (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
  (hk : ∀ v, 0 < Kv r v)
  (d : G.Dart) (hd3 : Fz r d = 3)
  (hxy : (Fz r (r.symm d) = 6 ∧ (Fz r (r d) = 3 ∨ Fz r (r d) = 6 ∨ Fz r (r d) = 7)) ∨
         (Fz r (r d) = 6 ∧ (Fz r (r.symm d) = 3 ∨ Fz r (r.symm d) = 6 ∨ Fz r (r.symm d) = 7))) :
  1 / 84 ≤ m6 r d := by
 unfold m6; rw [hd3]
 set L := k8 r d.fst
 have hLs : L.Pairwise (· ≤ ·) := k3 r d.fst
 have hpos : 0 < z4 L := by rw [← z8]; exact hk d.fst
 rcases v5 r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
 · rw [hd3] at hp
   rcases hxy with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2 | h2 | h2⟩
   · have hL : L = [3, 3, 6] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
     rw [hL]; unfold q8 z4; norm_num
   · have hL : L = [3, 6, 6] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
     rw [hL]; unfold q8 z4; norm_num
   · have hL : L = [3, 6, 7] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp.trans (List.Perm.cons 3 (List.Perm.swap 6 7 [])))
     rw [hL]; unfold q8 z4; norm_num
   · have hL : L = [3, 3, 6] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp.trans (List.Perm.cons 3 (List.Perm.swap 3 6 [])))
     rw [hL]; unfold q8 z4; norm_num
   · have hL : L = [3, 6, 6] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
     rw [hL]; unfold q8 z4; norm_num
   · have hL : L = [3, 6, 7] := z3 hLs (by decide) (by rw [h1, h2] at hp; exact hp)
     rw [hL]; unfold q8 z4; norm_num
 · rw [hd3] at hp
   set z := Fz r (r (r d))
   have hz3 : 3 ≤ z := hf _
   have hz_inv : (z : ℚ)⁻¹ ≤ 1 / 3 := by simpa using z1 (by omega : 0 < 3) hz3
   have hp_pos : 0 < z4 [3, Fz r (r d), z, Fz r (r.symm d)] := by rw [← y9 hp]; exact hpos
   rcases hxy with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2 | h2 | h2⟩
   · rw [h1, h2] at hp hp_pos
     have hz5 : z ≤ 5 := by
       by_contra h; have h6 : 6 ≤ z := by omega
       have := z1 (by omega : 0 < 6) h6; unfold z4 at hp_pos; simp at hp_pos; norm_num at this; linarith
     have hP : L.Perm [3, 3, z, 6] := hp
     interval_cases z
     · have hL : L = [3, 3, 3, 6] := z3 hLs (by decide) hP
       rw [hL]; unfold q8 z4; norm_num
     · have hL : L = [3, 3, 4, 6] := z3 hLs (by decide) hP
       rw [hL]; unfold q8 z4; norm_num
     · have hL : L = [3, 3, 5, 6] := z3 hLs (by decide) hP
       rw [hL]; unfold q8 z4; norm_num
   · rw [h1, h2] at hp_pos; unfold z4 at hp_pos; simp at hp_pos; linarith
   · rw [h1, h2] at hp_pos; unfold z4 at hp_pos; simp at hp_pos; linarith
   · rw [h1, h2] at hp hp_pos
     have hz5 : z ≤ 5 := by
       by_contra h; have h6 : 6 ≤ z := by omega
       have := z1 (by omega : 0 < 6) h6; unfold z4 at hp_pos; simp at hp_pos; norm_num at this; linarith
     have hP : L.Perm [3, 3, z, 6] := hp.trans (by
       have : ([3, 6, z, 3] : List ℕ).Perm [3, 3, z, 6] := by
         apply List.Perm.cons 3
         exact (List.Perm.swap z 6 [3]).trans ((List.Perm.cons z (List.Perm.swap 3 6 [])).trans (List.Perm.swap 3 z [6]))
       exact this)
     interval_cases z
     · have hL : L = [3, 3, 3, 6] := z3 hLs (by decide) hP
       rw [hL]; unfold q8 z4; norm_num
     · have hL : L = [3, 3, 4, 6] := z3 hLs (by decide) hP
       rw [hL]; unfold q8 z4; norm_num
     · have hL : L = [3, 3, 5, 6] := z3 hLs (by decide) hP
       rw [hL]; unfold q8 z4; norm_num
   · rw [h1, h2] at hp_pos; unfold z4 at hp_pos; simp at hp_pos; linarith
   · rw [h1, h2] at hp_pos; unfold z4 at hp_pos; simp at hp_pos; linarith
 · exfalso; rw [hd3] at hp
   have hp_pos : 0 < z4 [3, Fz r (r d), Fz r (r (r d)), Fz r (r (r (r d))), Fz r (r.symm d)] := by
     rw [← y9 hp]; exact hpos
   have ha := z1 (by omega : 0 < 3) (hf (r (r d)))
   have hb := z1 (by omega : 0 < 3) (hf (r (r (r d))))
   unfold z4 at hp_pos; simp at hp_pos; norm_num at ha hb
   rcases hxy with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2 | h2 | h2⟩ <;> (rw [h1, h2] at hp_pos; norm_num at hp_pos; linarith)
private lemma Y0 [DecidableRel G.Adj] (r : EP G.Dart)
  (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
  (hk : ∀ v, 0 < Kv r v)
  (d : G.Dart) (hd3 : Fz r d = 3)
  (hl3 : Fz r (r.symm d) = 3) (hr3 : Fz r (r d) = 3)
  (hb : (Fz r (r (r d)) = 3 ∨ Fz r (r (r d)) = 4 ∨ Fz r (r (r d)) = 5 ∨ Fz r (r (r d)) = 7) ∨
        (Fz r (r.symm (r.symm d)) = 3 ∨ Fz r (r.symm (r.symm d)) = 4 ∨
         Fz r (r.symm (r.symm d)) = 5 ∨ Fz r (r.symm (r.symm d)) = 7)) :
  1 / 168 ≤ m6 r d := by
 unfold m6; rw [hd3]
 set L := k8 r d.fst
 have hLs : L.Pairwise (· ≤ ·) := k3 r d.fst
 have hpos : 0 < z4 L := by rw [← z8]; exact hk d.fst
 rcases v5 r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
 · rw [hd3, hl3, hr3] at hp
   have hL : L = [3, 3, 3] := z3 hLs (by decide) hp
   rw [hL]; unfold q8 z4; norm_num
 · rw [hd3, hl3, hr3] at hp
   have hper := (u1 r hr d h4).1
   have hrs2 : r.symm (r.symm d) = r (r d) := by
     apply r.injective; apply r.injective
     rw [apply_symm_apply, apply_symm_apply]; exact hper.symm
   rw [hrs2] at hb
   have hb' : Fz r (r (r d)) = 3 ∨ Fz r (r (r d)) = 4 ∨ Fz r (r (r d)) = 5 ∨ Fz r (r (r d)) = 7 := by
     rcases hb with h | h <;> exact h
   have hP : L.Perm [3, 3, 3, Fz r (r (r d))] := hp.trans (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 3 _ [])))
   rcases hb' with h | h | h | h
   · have hL : L = [3, 3, 3, 3] := z3 hLs (by decide) (by rw [h] at hP; exact hP)
     rw [hL]; unfold q8 z4; norm_num
   · have hL : L = [3, 3, 3, 4] := z3 hLs (by decide) (by rw [h] at hP; exact hP)
     rw [hL]; unfold q8 z4; norm_num
   · have hL : L = [3, 3, 3, 5] := z3 hLs (by decide) (by rw [h] at hP; exact hP)
     rw [hL]; unfold q8 z4; norm_num
   · have hL : L = [3, 3, 3, 7] := z3 hLs (by decide) (by rw [h] at hP; exact hP)
     rw [hL]; unfold q8 z4; norm_num
 · rw [hd3, hl3, hr3] at hp
   have hper := (m4 r hr d h5).1
   have hrs2 : r.symm (r.symm d) = r (r (r d)) := by
     apply r.injective; apply r.injective
     rw [apply_symm_apply, apply_symm_apply]; exact hper.symm
   rw [hrs2] at hb
   set x := Fz r (r (r d))
   set y := Fz r (r (r (r d)))
   have hx3 : 3 ≤ x := hf _; have hy3 : 3 ≤ y := hf _
   have hp_pos : 0 < z4 [3, 3, x, y, 3] := by rw [← y9 hp]; exact hpos
   unfold z4 at hp_pos; simp at hp_pos
   have hP : L.Perm [3, 3, 3, x, y] := hp.trans (List.Perm.cons 3 (List.Perm.cons 3
     ((List.Perm.cons x (List.Perm.swap 3 y [])).trans (List.Perm.swap 3 x [y]))))
   have hxy_bound : (x = 3 ∧ (y = 3 ∨ y = 4 ∨ y = 5)) ∨ ((x = 4 ∨ x = 5) ∧ y = 3) := by
     have hx_le5 : x ≤ 5 := by
       by_contra h; have h6 : 6 ≤ x := by omega
       have h1 := z1 (by omega : 0 < 6) h6
       have h2 := z1 (by omega : 0 < 3) hy3
       norm_num at h1 h2; linarith
     have hy_le5 : y ≤ 5 := by
       by_contra h; have h6 : 6 ≤ y := by omega
       have h1 := z1 (by omega : 0 < 3) hx3
       have h2 := z1 (by omega : 0 < 6) h6
       norm_num at h1 h2; linarith
     have hnot44 : ¬ (4 ≤ x ∧ 4 ≤ y) := by
       rintro ⟨h1, h2⟩
       have h1' := z1 (by omega : 0 < 4) h1
       have h2' := z1 (by omega : 0 < 4) h2
       norm_num at h1' h2'; linarith
     omega
   rcases hxy_bound with ⟨hx, hy | hy | hy⟩ | ⟨hx | hx, hy⟩
   · have hL : L = [3, 3, 3, 3, 3] := z3 hLs (by decide) (by rw [hx, hy] at hP; exact hP)
     rw [hL]; simp [q8, z4]; norm_num
   · have hL : L = [3, 3, 3, 3, 4] := z3 hLs (by decide) (by rw [hx, hy] at hP; exact hP)
     rw [hL]; simp [q8, z4]; norm_num
   · have hL : L = [3, 3, 3, 3, 5] := z3 hLs (by decide) (by rw [hx, hy] at hP; exact hP)
     rw [hL]; simp [q8, z4]; norm_num
   · have hL : L = [3, 3, 3, 3, 4] := z3 hLs (by decide) (by rw [hx, hy] at hP; exact hP.trans (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 3 4 [])))))
     rw [hL]; simp [q8, z4]; norm_num
   · have hL : L = [3, 3, 3, 3, 5] := z3 hLs (by decide) (by rw [hx, hy] at hP; exact hP.trans (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.cons 3 (List.Perm.swap 3 5 [])))))
     rw [hL]; simp [q8, z4]; norm_num
private lemma W2 [DecidableRel G.Adj] (r : EP G.Dart)
  (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
  (hk : ∀ v, 0 < Kv r v)
  (d : G.Dart) (hd3 : Fz r d = 3)
  (hlr : (Fz r (r.symm d) = 7 ∧ Fz r (r d) = 3) ∨
         (Fz r (r.symm d) = 3 ∧ Fz r (r d) = 7)) :
  (Fz r (r (r d)) = 3 ∨ Fz r (r (r d)) = 4 ∨ Fz r (r (r d)) = 5 ∨ Fz r (r (r d)) = 7) ∧
  (Fz r (r.symm (r.symm d)) = 3 ∨ Fz r (r.symm (r.symm d)) = 4 ∨
   Fz r (r.symm (r.symm d)) = 5 ∨ Fz r (r.symm (r.symm d)) = 7) := by
 have hpos : 0 < z4 (k8 r d.fst) := by rw [← z8]; exact hk d.fst
 rcases v5 r hr hmin hf hmax hk d with ⟨h3, _⟩ | ⟨h4, hp⟩ | ⟨h5, hp⟩
 · have hper := (w3 r hr d h3).1
   have hr2 : r (r d) = r.symm d := (Equiv.eq_symm_apply r).mpr hper
   have hrs2 : r.symm (r.symm d) = r d := by
     apply r.injective; apply r.injective
     rw [apply_symm_apply, apply_symm_apply]; exact hper.symm
   rw [hr2, hrs2]; rcases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
 · have hper := (u1 r hr d h4).1
   have hrs2 : r.symm (r.symm d) = r (r d) := by
     apply r.injective; apply r.injective
     rw [apply_symm_apply, apply_symm_apply]; exact hper.symm
   rw [hrs2, and_self]
   rw [hd3] at hp
   have hp_pos : 0 < z4 [3, Fz r (r d), Fz r (r (r d)), Fz r (r.symm d)] := by
     rw [← y9 hp]; exact hpos
   have hz3 : 3 ≤ Fz r (r (r d)) := hf _
   have hz5 : Fz r (r (r d)) ≤ 5 := by
     by_contra h; have h6 : 6 ≤ Fz r (r (r d)) := by omega
     have := z1 (by omega : 0 < 6) h6
     unfold z4 at hp_pos; simp at hp_pos; norm_num at this
     rcases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hp_pos; norm_num at hp_pos; linarith)
   omega
 · exfalso; rw [hd3] at hp
   have hp_pos : 0 < z4 [3, Fz r (r d), Fz r (r (r d)), Fz r (r (r (r d))), Fz r (r.symm d)] := by
     rw [← y9 hp]; exact hpos
   have ha := z1 (by omega : 0 < 3) (hf (r (r d)))
   have hb := z1 (by omega : 0 < 3) (hf (r (r (r d))))
   unfold z4 at hp_pos; simp at hp_pos; norm_num at ha hb
   rcases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hp_pos; norm_num at hp_pos; linarith)
private lemma e0 {k : ℕ} [NeZero k] (hk0 : 0 < k)
  (S R : Finset (ZMod k)) (hdisj : Disjoint S R) (hunion : S ∪ R = univ)
  (hSne : S.Nonempty) (hP1 : 1 ≤ (univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ R)).card) :
  let BL := univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ R ∧ i - 1 ∈ S)
  let BR := univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ R ∧ i + 2 ∈ S)
  1 ≤ (BL ∪ BR).card ∧
  (2 ≤ (univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ R)).card → 2 ≤ (BL ∪ BR).card) := by
 classical
 intro BL BR
 let P := univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ R)
 have hnotS_R : ∀ x : ZMod k, x ∉ S → x ∈ R := fun x h => by
   have hx : x ∈ S ∪ R := by rw [hunion]; exact mem_univ x
   exact (mem_union.mp hx).resolve_left h
 have hwalk_left : ∀ i ∈ P, ∃ t : ℕ, t < k ∧ (i - (t : ZMod k)) ∈ BL ∧
     ∀ s : ℕ, s ≤ t → (i - (s : ZMod k)) ∈ R := by
  intro i hiP
  have hexS : ∃ t : ℕ, t < k ∧ (i - ((t + 1 : ℕ) : ZMod k)) ∈ S := by
   obtain ⟨j, hjS⟩ := hSne
   refine ⟨(i - j - 1).val, val_lt _, ?_⟩
   have heq : i - (((i - j - 1).val + 1 : ℕ) : ZMod k) = j := by
     push_cast; rw [natCast_zmod_val]; ring
   rwa [heq]
  let t0 := Nat.find hexS
  have ht0 := Nat.find_spec hexS
  have hmin_t : ∀ s < t0, (i - ((s + 1 : ℕ) : ZMod k)) ∉ S := fun s hs => fun hS =>
    Nat.find_min hexS hs ⟨by omega, hS⟩
  have hallR : ∀ s ≤ t0, (i - (s : ZMod k)) ∈ R := by
   intro s hs
   cases s with
   | zero => simpa using (mem_filter.mp hiP).2.1
   | succ s' => exact hnotS_R _ (hmin_t s' (by omega))
  refine ⟨t0, ht0.1, mem_filter.mpr ⟨mem_univ _, hallR t0 le_rfl, ?_, ?_⟩, hallR⟩
  · cases ht0eq : t0 with
    | zero => simpa using (mem_filter.mp hiP).2.2
    | succ t' =>
      have heq : i - ((t' + 1 : ℕ) : ZMod k) + 1 = i - (t' : ZMod k) := by push_cast; ring
      rw [heq]; exact hallR t' (by omega)
  · have heq : i - (t0 : ZMod k) - 1 = i - ((t0 + 1 : ℕ) : ZMod k) := by push_cast; ring
    rw [heq]; exact ht0.2
 have hwalk_right : ∀ i ∈ P, ∃ t : ℕ, t < k ∧ (i + (t : ZMod k)) ∈ BR := by
  intro i hiP
  have hexS : ∃ t : ℕ, t < k ∧ (i + ((t + 2 : ℕ) : ZMod k)) ∈ S := by
   obtain ⟨j, hjS⟩ := hSne
   refine ⟨(j - i - 2).val, val_lt _, ?_⟩
   have heq : i + (((j - i - 2).val + 2 : ℕ) : ZMod k) = j := by
     push_cast; rw [natCast_zmod_val]; ring
   rwa [heq]
  let t0 := Nat.find hexS
  have ht0 := Nat.find_spec hexS
  have hmin_t : ∀ s < t0, (i + ((s + 2 : ℕ) : ZMod k)) ∉ S := fun s hs => fun hS =>
    Nat.find_min hexS hs ⟨by omega, hS⟩
  have hallR : ∀ s ≤ t0 + 1, (i + (s : ZMod k)) ∈ R := by
   intro s hs
   cases s with
   | zero => simpa using (mem_filter.mp hiP).2.1
   | succ s' =>
     cases s' with
     | zero => simpa using (mem_filter.mp hiP).2.2
     | succ s'' => exact hnotS_R _ (hmin_t s'' (by omega))
  refine ⟨t0, ht0.1, mem_filter.mpr ⟨mem_univ _, hallR t0 (by omega), ?_, ?_⟩⟩
  · have heq : i + (t0 : ZMod k) + 1 = i + ((t0 + 1 : ℕ) : ZMod k) := by push_cast; ring
    rw [heq]; exact hallR (t0 + 1) le_rfl
  · have heq : i + (t0 : ZMod k) + 2 = i + ((t0 + 2 : ℕ) : ZMod k) := by push_cast; ring
    rw [heq]; exact ht0.2
 constructor
 · change 1 ≤ P.card at hP1
   obtain ⟨i0, hi0P⟩ := card_pos.mp (by omega : 0 < P.card)
   obtain ⟨t0, _, hBL, _⟩ := hwalk_left i0 hi0P
   exact card_pos.mpr ⟨i0 - (t0 : ZMod k), Finset.mem_union_left BR hBL⟩
 · intro hP2
   change 2 ≤ P.card at hP2
   by_contra hlt
   obtain ⟨i1, hi1P, i2, hi2P, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
   obtain ⟨t1, _, hBL1, hallR1⟩ := hwalk_left i1 hi1P
   obtain ⟨t2, _, hBL2, hallR2⟩ := hwalk_left i2 hi2P
   obtain ⟨r1, _, hBR1⟩ := hwalk_right i1 hi1P
   let j1 := i1 - (t1 : ZMod k); let j2 := i2 - (t2 : ZMod k); let q1 := i1 + (r1 : ZMod k)
   have hj1B : j1 ∈ BL ∪ BR := Finset.mem_union_left BR hBL1
   have hj2B : j2 ∈ BL ∪ BR := Finset.mem_union_left BR hBL2
   have hq1B : q1 ∈ BL ∪ BR := Finset.mem_union_right BL hBR1
   have hBeq : ∀ x ∈ BL ∪ BR, ∀ y ∈ BL ∪ BR, x = y := fun x hx y hy => by
     by_contra hxy; have := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩; omega
   have hj12 : j1 = j2 := hBeq j1 hj1B j2 hj2B
   have hj1q1 : j1 = q1 := hBeq j1 hj1B q1 hq1B
   have hq1_2S : j1 + 2 ∈ S := by rw [hj1q1]; exact (mem_filter.mp hBR1).2.2.2
   have ht1_0 : t1 = 0 := by
     by_contra hne
     have hmemR : j1 + 2 ∈ R := by
       by_cases h1 : t1 = 1
       · have : j1 + 2 = i1 + 1 := by simp [j1, h1]; ring
         rw [this]; exact (mem_filter.mp hi1P).2.2
       · have hge2 : 2 ≤ t1 := by omega
         have : j1 + 2 = i1 - ((t1 - 2 : ℕ) : ZMod k) := by
           simp only [j1]; rw [Nat.cast_sub hge2]; push_cast; ring
         rw [this]; exact hallR1 (t1 - 2) (by omega)
     exact disjoint_left.mp hdisj hq1_2S hmemR
   have ht2_0 : t2 = 0 := by
     by_contra hne
     have hmemR : j2 + 2 ∈ R := by
       by_cases h1 : t2 = 1
       · have : j2 + 2 = i2 + 1 := by simp [j2, h1]; ring
         rw [this]; exact (mem_filter.mp hi2P).2.2
       · have hge2 : 2 ≤ t2 := by omega
         have : j2 + 2 = i2 - ((t2 - 2 : ℕ) : ZMod k) := by
           simp only [j2]; rw [Nat.cast_sub hge2]; push_cast; ring
         rw [this]; exact hallR2 (t2 - 2) (by omega)
     rw [← hj12] at hmemR
     exact disjoint_left.mp hdisj hq1_2S hmemR
   have hi1_eq : i1 = j1 := by simp [j1, ht1_0]
   have hi2_eq : i2 = j2 := by simp [j2, ht2_0]
   exact hne12 (by rw [hi1_eq, hi2_eq, hj12])
private lemma q5 [DecidableRel G.Adj] (r : EP G.Dart)
  (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
  (hk : ∀ v, 0 < Kv r v)
  (a : G.Dart) (k : ℕ) (hka : Fz r a = k) (hk40 : k = 40 ∨ k = 41)
  (hcrowd : 26 ≤ (univ.filter (fun e : G.Dart =>
    (Fp r).SameCycle a e ∧ k8 r e.fst = [3, 7, k])).card) :
  0 < k9 r a := by
 classical
 have hk0 : 0 < k := by omega
 have : NeZero k := ⟨by omega⟩
 rw [u9 r a k hka hk0]
 have h7types : ∀ i : ZMod k,
   k8 r (z5 r a k i).fst = [3, 7, k] ∨ k8 r (z5 r a k i).fst = [3, 3, 3, k] ∨
   k8 r (z5 r a k i).fst = [3, 6, k] ∨ k8 r (z5 r a k i).fst = [4, 4, k] ∨
   k8 r (z5 r a k i).fst = [3, 5, k] ∨ k8 r (z5 r a k i).fst = [3, 4, k] ∨
   k8 r (z5 r a k i).fst = [3, 3, k] := by
  intro i
  set L := k8 r (z5 r a k i).fst
  have hLs : L.Pairwise (· ≤ ·) := k3 r (z5 r a k i).fst
  have hpos : 0 < z4 L := by rw [← z8]; exact hk _
  have hs := v9 r a k hka hk0 i
  rcases z9 r hr hmin hf hmax hk a k hka (by omega) i with ⟨_, _, _, hfv4⟩ | ⟨_, hp', _⟩
  · right; left; exact hfv4
  · change L.Perm _ at hp'
    generalize z0 r a k (i - 1) = s1 at hp'
    generalize z0 r a k i = s2 at hp'
    have h1 : 3 ≤ s1 := by
      have : s1 ∈ L := hp'.mem_iff.mpr (by simp)
      obtain ⟨d, _, rfl⟩ := (v4 r _ s1).mp this; exact hf d
    have h2 : 3 ≤ s2 := by
      have : s2 ∈ L := hp'.mem_iff.mpr (by simp)
      obtain ⟨d, _, rfl⟩ := (v4 r _ s2).mp this; exact hf d
    have hp_pos : 0 < z4 [s1, s2, k] := by rw [← y9 hp']; exact hpos
    unfold z4 at hp_pos; simp at hp_pos
    have hkinv : (k : ℚ)⁻¹ ≤ 1 / 40 := by simpa using z1 (by omega : 0 < 40) (by omega : 40 ≤ k)
    have hmin4 : min s1 s2 ≤ 4 := by
      by_contra h
      have h5a : 5 ≤ s1 := by omega
      have h5b : 5 ≤ s2 := by omega
      have ha := z1 (by omega : 0 < 5) h5a
      have hb := z1 (by omega : 0 < 5) h5b
      norm_num at ha hb; linarith
    have hcases : (s1 = 3 ∧ s2 ≤ 7) ∨ (s2 = 3 ∧ s1 ≤ 7) ∨ (s1 = 4 ∧ s2 = 4) := by
      have hn38 : ¬ (s1 = 3 ∧ 8 ≤ s2) := by
        rintro ⟨rfl, h8⟩; have := z1 (by omega : 0 < 8) h8; norm_num at hp_pos this; linarith
      have hn83 : ¬ (s2 = 3 ∧ 8 ≤ s1) := by
        rintro ⟨rfl, h8⟩; have := z1 (by omega : 0 < 8) h8; norm_num at hp_pos this; linarith
      have hn45 : ¬ (s1 = 4 ∧ 5 ≤ s2) := by
        rintro ⟨rfl, h5⟩; have := z1 (by omega : 0 < 5) h5; norm_num at hp_pos this; linarith
      have hn54 : ¬ (s2 = 4 ∧ 5 ≤ s1) := by
        rintro ⟨rfl, h5⟩; have := z1 (by omega : 0 < 5) h5; norm_num at hp_pos this; linarith
      omega
    rcases hcases with ⟨rfl, hs2le⟩ | ⟨rfl, hs1le⟩ | ⟨rfl, rfl⟩
    · interval_cases s2
      · right; right; right; right; right; right; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) hp'
      · right; right; right; right; right; left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) hp'
      · right; right; right; right; left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) hp'
      · right; right; left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) hp'
      · left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) hp'
    · interval_cases s1
      · right; right; right; right; right; right; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) hp'
      · right; right; right; right; right; left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) (hp'.trans (List.Perm.swap 3 4 [k]))
      · right; right; right; right; left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) (hp'.trans (List.Perm.swap 3 5 [k]))
      · right; right; left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) (hp'.trans (List.Perm.swap 3 6 [k]))
      · left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) (hp'.trans (List.Perm.swap 3 7 [k]))
    · right; right; right; left; exact z3 hLs (by rcases hk40 with rfl | rfl <;> decide) hp'
 let S := univ.filter (fun i : ZMod k => k8 r (z5 r a k i).fst = [3, 7, k])
 let R := univ.filter (fun i : ZMod k => k8 r (z5 r a k i).fst ≠ [3, 7, k])
 have hScard : 26 ≤ S.card := by
  have hbij : (univ.filter (fun e : G.Dart => (Fp r).SameCycle a e ∧ k8 r e.fst = [3, 7, k])).card = S.card := by
   symm; apply card_bij (fun i _ => z5 r a k i)
   · intro i hi; exact mem_filter.mpr ⟨mem_univ _, Z5 i, (mem_filter.mp hi).2⟩
   · intro i _ j _ h; exact U8 hka hk0 h
   · intro e he
     obtain ⟨hsc, hfv⟩ := (mem_filter.mp he).2
     have hcard : (univ.filter (fun y => (Fp r).SameCycle a y)).card = k := by
       rw [← g0]; exact hka
     obtain ⟨_, _, _, hiff⟩ := j3 (Fp r) a
     rw [hcard] at hiff
     obtain ⟨t, ht, rfl⟩ := (hiff e).mp hsc
     refine ⟨(t : ZMod k), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
     · unfold z5; rw [val_natCast, Nat.mod_eq_of_lt ht]; exact hfv
     · unfold z5; rw [val_natCast, Nat.mod_eq_of_lt ht]
  omega
 have hSR_disj : Disjoint S R := by
  rw [disjoint_left]; intro i h1 h2
  exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
 have hSR_union : S ∪ R = univ := by
  ext i; simp only [S, R, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
 have hSR_card : S.card + R.card = k := by
  have := card_union_of_disjoint hSR_disj
  rw [hSR_union, card_univ, ZMod.card] at this; omega
 let ex37 : ℚ := (1 / 3 + 1 / 7 + (k : ℚ)⁻¹ - 1 / 2) - 1 / 105
 let ex333 : ℚ := (k : ℚ)⁻¹ - 1 / 105
 have hdChg_S : ∀ i ∈ S, y5 r (z5 r a k i) = ex37 := by
  intro i hi
  have hfv := (mem_filter.mp hi).2
  unfold y5 y6; rw [hfv, w0 hka i]
  rcases hk40 with rfl | rfl <;> (unfold u5 z4 ex37; norm_num [k2, inL, u3])
 have hdChg_R : ∀ i ∈ R, ex333 ≤ y5 r (z5 r a k i) := by
  intro i hi
  have hne := (mem_filter.mp hi).2
  unfold y5 y6; rw [w0 hka i]
  rcases h7types i with h | h | h | h | h | h | h
  · exact False.elim (hne h)
  · rw [h]; rcases hk40 with rfl | rfl <;> (unfold u5 z4 ex333; norm_num [k2, inL, u3])
  · rw [h]; rcases hk40 with rfl | rfl <;> (unfold u5 z4 ex333; norm_num [k2, inL, u3])
  · rw [h]; rcases hk40 with rfl | rfl <;> (unfold u5 z4 ex333; norm_num [k2, inL, u3])
  · rw [h]; rcases hk40 with rfl | rfl <;> (unfold u5 z4 ex333; norm_num [k2, inL, u3])
  · rw [h]; rcases hk40 with rfl | rfl <;> (unfold u5 z4 ex333; norm_num [k2, inL, u3])
  · rw [h]; rcases hk40 with rfl | rfl <;> (unfold u5 z4 ex333; norm_num [k2, inL, u3])
 have hS_sides : ∀ i : ZMod k, i ∈ S →
   (z0 r a k (i - 1) = 3 ∧ z0 r a k i = 7) ∨ (z0 r a k (i - 1) = 7 ∧ z0 r a k i = 3) := by
  intro i hi
  have hfv := (mem_filter.mp hi).2
  have hd3 : Nat.card (G.neighborSet (z5 r a k i).fst) = 3 := by rw [← v6 r, hfv]; rfl
  have hs := v9 r a k hka hk0 i
  have hp := Z9 r hr (z5 r a k i) hd3
  rw [hfv, hs.1, hs.2.1, hs.2.2] at hp
  have h1m : z0 r a k (i - 1) ∈ ([3, 7, k] : List ℕ) := hp.mem_iff.mpr (by simp)
  have h2m : z0 r a k i ∈ ([3, 7, k] : List ℕ) := hp.mem_iff.mpr (by simp)
  have hc3 : ([k, z0 r a k i, z0 r a k (i - 1)] : List ℕ).count 3 = 1 := by
   rw [← hp.count_eq]; rcases hk40 with rfl | rfl <;> decide
  have hc7 : ([k, z0 r a k i, z0 r a k (i - 1)] : List ℕ).count 7 = 1 := by
   rw [← hp.count_eq]; rcases hk40 with rfl | rfl <;> decide
  simp only [mem_cons, not_mem_nil, or_false] at h1m h2m
  generalize z0 r a k (i - 1) = s1 at h1m hc3 hc7 ⊢
  generalize z0 r a k i = s2 at h2m hc3 hc7 ⊢
  rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
  · rw [h1, h2] at hc7; rcases hk40 with rfl | rfl <;> simp at hc7
  · exact Or.inl ⟨h1, h2⟩
  · rw [h1, h2] at hc7; rcases hk40 with rfl | rfl <;> simp at hc7
  · exact Or.inr ⟨h1, h2⟩
  · rw [h1, h2] at hc3; rcases hk40 with rfl | rfl <;> simp at hc3
  · rw [h1, h2] at hc3; rcases hk40 with rfl | rfl <;> simp at hc3
  · rw [h1, h2] at hc7; rcases hk40 with rfl | rfl <;> simp at hc7
  · rw [h1, h2] at hc3; rcases hk40 with rfl | rfl <;> simp at hc3
  · rw [h1, h2] at hc3; rcases hk40 with rfl | rfl <;> simp at hc3
 have h7_in_S : ∀ i : ZMod k, z0 r a k (i - 1) = 7 ∨ z0 r a k i = 7 → i ∈ S := by
  intro i h7
  have hs := v9 r a k hka hk0 i
  have h7m : 7 ∈ k8 r (z5 r a k i).fst := by
   rcases h7 with h | h
   · exact (v4 r _ 7).mpr ⟨r.symm (z5 r a k i), K0 r hr _, by rw [hs.2.2, h]⟩
   · exact (v4 r _ 7).mpr ⟨r (z5 r a k i), g3 r hr _, by rw [hs.2.1, h]⟩
  apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
  rcases h7types i with h | h | h | h | h | h | h
  · exact h
  all_goals (rw [h] at h7m; rcases hk40 with rfl | rfl <;> simp at h7m)
 let SL := univ.filter (fun i : ZMod k => i ∈ S ∧ z0 r a k i = 7)
 let SR := univ.filter (fun i : ZMod k => i ∈ S ∧ z0 r a k (i - 1) = 7)
 have hSLR_disj : Disjoint SL SR := by
  rw [disjoint_left]; intro i h1 h2
  have hs1 := (mem_filter.mp h1).2; have hs2 := (mem_filter.mp h2).2
  rcases hS_sides i hs1.1 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
 have hSLR_union : SL ∪ SR = S := by
  ext i; simp only [SL, SR, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hi; rcases hS_sides i hi with ⟨_, h⟩ | ⟨h, _⟩; exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩
 have hSLR_eq : SL.card = SR.card := by
  apply card_bij (fun i _ => i + 1)
  · intro i hi; have ⟨_, h7⟩ := (mem_filter.mp hi).2
    have h7' : z0 r a k (i + 1 - 1) = 7 := by rw [add_sub_cancel_right]; exact h7
    exact mem_filter.mpr ⟨mem_univ _, h7_in_S (i + 1) (Or.inl h7'), h7'⟩
  · intro i _ j _ h; linear_combination h
  · intro j hj; have ⟨_, h7⟩ := (mem_filter.mp hj).2
    exact ⟨j - 1, mem_filter.mpr ⟨mem_univ _, h7_in_S (j - 1) (Or.inr h7), h7⟩, sub_add_cancel j 1⟩
 have hS_even : S.card = 2 * SL.card := by
  rw [← hSLR_union, card_union_of_disjoint hSLR_disj, ← hSLR_eq]; omega
 let A := univ.filter (fun i : ZMod k => i ∈ SR ∧ i + 1 ∈ SL)
 have hA_tri : ∀ i ∈ A, 23 / 210 ≤ w9 r (z5 r a k i) := by
  intro i hi
  have ⟨hiR, hi1L⟩ := (mem_filter.mp hi).2
  have ⟨hiS, hprev7⟩ := (mem_filter.mp hiR).2
  have ⟨hi1S, hnext7⟩ := (mem_filter.mp hi1L).2
  have hi3 : z0 r a k i = 3 := by rcases hS_sides i hiS with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  unfold w9; rw [if_pos (show Fz r (z5 r a k i).symm = 3 from hi3)]
  have hap := j5 r (z5 r a k i) hi3
  set d := (Fp r) ((Fp r) (z5 r a k i).symm)
  have hsi := v9 r a k hka hk0 i
  have hsi1 := v9 r a k hka hk0 (i + 1)
  have hd3_i : Nat.card (G.neighborSet (z5 r a k i).fst) = 3 := by
    rw [← v6 r, (mem_filter.mp hiS).2]; rfl
  have hd3_i1 : Nat.card (G.neighborSet (z5 r a k (i + 1)).fst) = 3 := by
    rw [← v6 r, (mem_filter.mp hi1S).2]; rfl
  have hper_i := (w3 r hr _ hd3_i).1
  have hr2_i : r (r (z5 r a k i)) = r.symm (z5 r a k i) := (Equiv.eq_symm_apply r).mpr hper_i
  have hper_i1 := (w3 r hr _ hd3_i1).1
  have hrs2_i1 : r.symm (r.symm (z5 r a k (i + 1))) = r (z5 r a k (i + 1)) := by
    apply r.injective; apply r.injective
    rw [apply_symm_apply, apply_symm_apply]; exact hper_i1.symm
  have hfl : Fz r (r.symm d) = 7 := by rw [hap.2.2.2.1, hr2_i, hsi.2.2, hprev7]
  have hfr : Fz r (r d) = 7 := by rw [hap.2.2.2.2, m0 hka hk0 i, hrs2_i1, hsi1.2.1, hnext7]
  unfold m6; rw [hap.1]
  have hLd : k8 r d.fst = [3, 7, 7] := by
    have hpos_d : 0 < z4 (k8 r d.fst) := by rw [← z8]; exact hk d.fst
    rcases v5 r hr hmin hf hmax hk d with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · rw [hap.1, hfl, hfr] at hp; exact z3 (k3 r d.fst) (by decide) hp
    · exfalso; rw [hap.1, hfl, hfr] at hp
      have hp_pos : 0 < z4 [3, 7, Fz r (r (r d)), 7] := by rw [← y9 hp]; exact hpos_d
      have h3 := z1 (by omega : 0 < 3) (hf (r (r d)))
      unfold z4 at hp_pos; simp at hp_pos; norm_num at h3; linarith
    · exfalso; rw [hap.1, hfl, hfr] at hp
      have hp_pos : 0 < z4 [3, 7, Fz r (r (r d)), Fz r (r (r (r d))), 7] := by
        rw [← y9 hp]; exact hpos_d
      have h3a := z1 (by omega : 0 < 3) (hf (r (r d)))
      have h3b := z1 (by omega : 0 < 3) (hf (r (r (r d))))
      unfold z4 at hp_pos; simp at hp_pos; norm_num at h3a h3b; linarith
  rw [hLd]; unfold q8 z4; norm_num
 have hsum_split : ∑ i : ZMod k, y0 r (z5 r a k i) =
   (∑ i : ZMod k, y5 r (z5 r a k i)) + ∑ i : ZMod k, w9 r (z5 r a k i) := by
  simp only [y0, sum_add_distrib]
 rw [hsum_split]
 have hdir_base : (S.card : ℚ) * ex37 + (R.card : ℚ) * ex333 ≤ ∑ i : ZMod k, y5 r (z5 r a k i) := by
  rw [← hSR_union, sum_union hSR_disj]
  have h1 : ∑ i ∈ S, y5 r (z5 r a k i) = (S.card : ℚ) * ex37 := by
   rw [sum_congr rfl hdChg_S, sum_const, nsmul_eq_mul]
  have h2 : (R.card : ℚ) * ex333 ≤ ∑ i ∈ R, y5 r (z5 r a k i) := by
   have := sum_le_sum hdChg_R; rwa [sum_const, nsmul_eq_mul] at this
  linarith
 have htri_A : (A.card : ℚ) * (23 / 210) ≤ ∑ i : ZMod k, w9 r (z5 r a k i) := by
  have h1 : ∑ i ∈ A, w9 r (z5 r a k i) ≤ ∑ i : ZMod k, w9 r (z5 r a k i) :=
   Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => v7 r _)
  have h2 : (A.card : ℚ) * (23 / 210) ≤ ∑ i ∈ A, w9 r (z5 r a k i) := by
   have := sum_le_sum hA_tri; rwa [sum_const, nsmul_eq_mul] at this
  linarith
 have hA_lb : SL.card ≤ R.card + A.card := by
  rw [hSLR_eq]
  have hsub : (SR \ A).card ≤ R.card := by
   apply Finset.card_le_card_of_injOn (fun i => i + 1)
   · intro i hi
     have hiR := (Finset.mem_sdiff.mp hi).1
     have hniA := (Finset.mem_sdiff.mp hi).2
     have ⟨hiS, hprev7⟩ := (mem_filter.mp hiR).2
     have hi3 : z0 r a k i = 3 := by rcases hS_sides i hiS with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
     apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
     intro h1S
     have h1L : i + 1 ∈ SL := by
       apply mem_filter.mpr
       refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h1S⟩, ?_⟩
       rcases hS_sides (i + 1) (mem_filter.mpr ⟨mem_univ _, h1S⟩) with ⟨_, h7⟩ | ⟨h7, _⟩
       · exact h7
       · rw [add_sub_cancel_right] at h7; omega
     exact hniA (mem_filter.mpr ⟨mem_univ _, hiR, h1L⟩)
   · intro i _ j _ h; linear_combination h
  have hAsub : A ⊆ SR := fun i hi => (mem_filter.mp hi).2.1
  have := Finset.card_sdiff_add_card_eq_card hAsub
  omega
 by_cases hSL14 : 14 ≤ SL.card
 · have hSLq : (14 : ℚ) ≤ SL.card := by exact_mod_cast hSL14
   have hSq : (S.card : ℚ) = 2 * SL.card := by exact_mod_cast hS_even
   have hSRq : (S.card : ℚ) + R.card = k := by exact_mod_cast hSR_card
   have hAq : (SL.card : ℚ) ≤ R.card + A.card := by exact_mod_cast hA_lb
   rcases hk40 with rfl | rfl <;> (unfold ex37 ex333 at hdir_base; norm_num at hdir_base hSRq; linarith)
 have hSL13 : SL.card = 13 := by omega
 have hS26 : S.card = 26 := by omega
 have hRk : R.card = k - 26 := by omega
 by_cases hApos : 1 ≤ A.card
 · have hAq : (1 : ℚ) ≤ A.card := by exact_mod_cast hApos
   rcases hk40 with rfl | rfl <;>
     (rw [hS26, hRk] at hdir_base; unfold ex37 ex333 at hdir_base; norm_num at hdir_base; linarith)
 have hA0 : A.card = 0 := by omega
 have hAempty : A = ∅ := card_eq_zero.mp hA0
 by_cases hbigR : ∃ j ∈ R, k8 r (z5 r a k j).fst = [3, 5, k] ∨
     k8 r (z5 r a k j).fst = [3, 4, k] ∨ k8 r (z5 r a k j).fst = [3, 3, k]
 · obtain ⟨j, hjR, hjfv⟩ := hbigR
   have hj_ge : ex333 + 1 / 80 ≤ y5 r (z5 r a k j) := by
     unfold y5 y6; rw [w0 hka j]
     rcases hjfv with h | h | h <;> rw [h] <;>
       (rcases hk40 with rfl | rfl <;> (simp [u5, z4, ex333, k2, inL, u3]; norm_num))
   have hdir_big : (S.card : ℚ) * ex37 + (R.card : ℚ) * ex333 + 1 / 80 ≤ ∑ i : ZMod k, y5 r (z5 r a k i) := by
     rw [← hSR_union, sum_union hSR_disj]
     have h1 : ∑ i ∈ S, y5 r (z5 r a k i) = (S.card : ℚ) * ex37 := by
       rw [sum_congr rfl hdChg_S, sum_const, nsmul_eq_mul]
     have h2 : (R.card : ℚ) * ex333 + 1 / 80 ≤ ∑ i ∈ R, y5 r (z5 r a k i) := by
       rw [← Finset.add_sum_erase _ _ hjR]
       have hrest : ((R.erase j).card : ℚ) * ex333 ≤ ∑ i ∈ R.erase j, y5 r (z5 r a k i) := by
         have := sum_le_sum (fun i (hi : i ∈ R.erase j) => hdChg_R i (Finset.mem_of_mem_erase hi))
         rwa [sum_const, nsmul_eq_mul] at this
       have hce : ((R.erase j).card : ℚ) + 1 = R.card := by
         have := Finset.card_erase_add_one hjR; exact_mod_cast this
       have hmul : ((R.erase j).card : ℚ) * ex333 + ex333 = (R.card : ℚ) * ex333 := by rw [← hce]; ring
       linarith
     linarith
   have htri0 : 0 ≤ ∑ i : ZMod k, w9 r (z5 r a k i) := sum_nonneg (fun _ _ => v7 r _)
   rcases hk40 with rfl | rfl <;>
     (rw [hS26, hRk] at hdir_big; unfold ex37 ex333 at hdir_big; norm_num at hdir_big; linarith)
 push Not at hbigR
 have hR3 : ∀ i ∈ R, k8 r (z5 r a k i).fst = [3, 3, 3, k] ∨
     k8 r (z5 r a k i).fst = [3, 6, k] ∨ k8 r (z5 r a k i).fst = [4, 4, k] := by
  intro i hi
  have hne := (mem_filter.mp hi).2
  have hnb := hbigR i hi
  rcases h7types i with h | h | h | h | h | h | h
  · exact False.elim (hne h)
  · left; exact h
  · right; left; exact h
  · right; right; exact h
  · exact False.elim (hnb.1 h)
  · exact False.elim (hnb.2.1 h)
  · exact False.elim (hnb.2.2 h)
 have hno44 : ∀ i : ZMod k, k8 r (z5 r a k i).fst ≠ [4, 4, k] := by
  intro i0 h44
  have h4step : ∀ j : ZMod k, k8 r (z5 r a k j).fst = [4, 4, k] →
      z0 r a k j = 4 ∧ k8 r (z5 r a k (j + 1)).fst = [4, 4, k] := by
   intro j hj
   have hd3 : Nat.card (G.neighborSet (z5 r a k j).fst) = 3 := by rw [← v6 r, hj]; rfl
   have hs := v9 r a k hka hk0 j
   have hp := Z9 r hr (z5 r a k j) hd3
   rw [hj, hs.1, hs.2.1, hs.2.2] at hp
   have h2m : z0 r a k j ∈ ([4, 4, k] : List ℕ) := hp.mem_iff.mpr (by simp)
   have hc4 : ([k, z0 r a k j, z0 r a k (j - 1)] : List ℕ).count 4 = 2 := by
     rw [← hp.count_eq]; rcases hk40 with rfl | rfl <;> decide
   have hsj4 : z0 r a k j = 4 := by
     simp only [mem_cons, not_mem_nil, or_false] at h2m
     rcases h2m with h | h | h
     · exact h
     · exact h
     · rw [h] at hc4; have : ([k, k, z0 r a k (j - 1)] : List ℕ).count 4 ≤ 1 := by
         generalize z0 r a k (j - 1) = x; rcases hk40 with rfl | rfl <;> (simp [List.count_cons]; split_ifs <;> omega)
       omega
   refine ⟨hsj4, ?_⟩
   have hs1 := v9 r a k hka hk0 (j + 1)
   have h4m : 4 ∈ k8 r (z5 r a k (j + 1)).fst :=
     (v4 r _ 4).mpr ⟨r.symm (z5 r a k (j + 1)), K0 r hr _, by rw [hs1.2.2, add_sub_cancel_right, hsj4]⟩
   by_cases h1S : j + 1 ∈ S
   · rw [(mem_filter.mp h1S).2] at h4m; rcases hk40 with rfl | rfl <;> simp at h4m
   · have h1R : j + 1 ∈ R := mem_filter.mpr ⟨mem_univ _, fun h => h1S (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
     rcases hR3 (j + 1) h1R with h | h | h
     · rw [h] at h4m; rcases hk40 with rfl | rfl <;> simp at h4m
     · rw [h] at h4m; rcases hk40 with rfl | rfl <;> simp at h4m
     · exact h
  have hall44 : ∀ t : ℕ, k8 r (z5 r a k (i0 + (t : ZMod k))).fst = [4, 4, k] := by
   intro t; induction t with
   | zero => simpa using h44
   | succ t ih => push_cast; rw [← add_assoc]; exact (h4step _ ih).2
  have hS_ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨j, hjS⟩ := hS_ne
  have hj44 := hall44 (j - i0).val
  rw [natCast_zmod_val, add_sub_cancel] at hj44
  have hj37 := (mem_filter.mp hjS).2
  rw [hj44] at hj37; simp at hj37
 have hR2 : ∀ i ∈ R, k8 r (z5 r a k i).fst = [3, 3, 3, k] ∨ k8 r (z5 r a k i).fst = [3, 6, k] := fun i hi => by
  rcases hR3 i hi with h | h | h; exact Or.inl h; exact Or.inr h; exact False.elim (hno44 i h)
 have hall3 : ∀ i : ZMod k, k8 r (z5 r a k i).fst = [3, 7, k] ∨
     k8 r (z5 r a k i).fst = [3, 3, 3, k] ∨ k8 r (z5 r a k i).fst = [3, 6, k] := fun i => by
  by_cases hiS : i ∈ S
  · left; exact (mem_filter.mp hiS).2
  · right; exact hR2 i (mem_filter.mpr ⟨mem_univ _, fun h => hiS (mem_filter.mpr ⟨mem_univ _, h⟩)⟩)
 have h36_sides : ∀ i : ZMod k, k8 r (z5 r a k i).fst = [3, 6, k] →
     (z0 r a k (i - 1) = 3 ∧ z0 r a k i = 6) ∨ (z0 r a k (i - 1) = 6 ∧ z0 r a k i = 3) := by
  intro i hfv
  have hd3 : Nat.card (G.neighborSet (z5 r a k i).fst) = 3 := by rw [← v6 r, hfv]; rfl
  have hs := v9 r a k hka hk0 i
  have hp := Z9 r hr (z5 r a k i) hd3
  rw [hfv, hs.1, hs.2.1, hs.2.2] at hp
  have h1m : z0 r a k (i - 1) ∈ ([3, 6, k] : List ℕ) := hp.mem_iff.mpr (by simp)
  have h2m : z0 r a k i ∈ ([3, 6, k] : List ℕ) := hp.mem_iff.mpr (by simp)
  have hc3 : ([k, z0 r a k i, z0 r a k (i - 1)] : List ℕ).count 3 = 1 := by
    rw [← hp.count_eq]; rcases hk40 with rfl | rfl <;> decide
  have hc6 : ([k, z0 r a k i, z0 r a k (i - 1)] : List ℕ).count 6 = 1 := by
    rw [← hp.count_eq]; rcases hk40 with rfl | rfl <;> decide
  simp only [mem_cons, not_mem_nil, or_false] at h1m h2m
  generalize z0 r a k (i - 1) = s1 at h1m hc3 hc6 ⊢
  generalize z0 r a k i = s2 at h2m hc3 hc6 ⊢
  rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2
  · rw [h1, h2] at hc6; rcases hk40 with rfl | rfl <;> simp at hc6
  · exact Or.inl ⟨h1, h2⟩
  · rw [h1, h2] at hc6; rcases hk40 with rfl | rfl <;> simp at hc6
  · exact Or.inr ⟨h1, h2⟩
  · rw [h1, h2] at hc3; rcases hk40 with rfl | rfl <;> simp at hc3
  · rw [h1, h2] at hc3; rcases hk40 with rfl | rfl <;> simp at hc3
  · rw [h1, h2] at hc6; rcases hk40 with rfl | rfl <;> simp at hc6
  · rw [h1, h2] at hc3; rcases hk40 with rfl | rfl <;> simp at hc3
  · rw [h1, h2] at hc3; rcases hk40 with rfl | rfl <;> simp at hc3
 have h3_opp_L : ∀ i : ZMod k, z0 r a k i = 3 →
     (k8 r (z5 r a k i).fst = [3, 7, k] → Fz r (r (r (z5 r a k i))) = 7) ∧
     (k8 r (z5 r a k i).fst = [3, 6, k] → Fz r (r (r (z5 r a k i))) = 6) ∧
     (k8 r (z5 r a k i).fst = [3, 3, 3, k] → Fz r (r (r (z5 r a k i))) = 3) := by
  intro i hi3
  have hs := v9 r a k hka hk0 i
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hd3 : Nat.card (G.neighborSet (z5 r a k i).fst) = 3 := by rw [← v6 r, h]; rfl
    have hr2 : r (r (z5 r a k i)) = r.symm (z5 r a k i) := (Equiv.eq_symm_apply r).mpr (w3 r hr _ hd3).1
    rw [hr2, hs.2.2]
    rcases hS_sides i (mem_filter.mpr ⟨mem_univ _, h⟩) with ⟨_, h7⟩ | ⟨h7, _⟩ <;> omega
  · have hd3 : Nat.card (G.neighborSet (z5 r a k i).fst) = 3 := by rw [← v6 r, h]; rfl
    have hr2 : r (r (z5 r a k i)) = r.symm (z5 r a k i) := (Equiv.eq_symm_apply r).mpr (w3 r hr _ hd3).1
    rw [hr2, hs.2.2]
    rcases h36_sides i h with ⟨_, h6⟩ | ⟨h6, _⟩ <;> omega
  · have hd4 : Nat.card (G.neighborSet (z5 r a k i).fst) = 4 := by rw [← v6 r, h]; rfl
    have hp := Z8 r hr (z5 r a k i) hd4; rw [h, hs.1] at hp
    have hm : Fz r (r (r (z5 r a k i))) ∈ ([3, 3, 3, k] : List ℕ) := hp.mem_iff.mpr (by simp)
    have hne : Fz r (r (r (z5 r a k i))) ≠ k := by
      intro he
      have hc : 2 ≤ ([k, Fz r (r (z5 r a k i)), Fz r (r (r (z5 r a k i))), Fz r (r.symm (z5 r a k i))] : List ℕ).count k := by
        rw [he]; simp [List.count_cons]; omega
      rw [← hp.count_eq] at hc; rcases hk40 with rfl | rfl <;> simp at hc
    simp only [mem_cons, not_mem_nil, or_false] at hm; rcases hm with h' | h' | h' | h' <;> omega
 have h3_opp_R : ∀ i : ZMod k, z0 r a k i = 3 →
     (k8 r (z5 r a k (i + 1)).fst = [3, 7, k] → Fz r (r.symm (r.symm (z5 r a k (i + 1)))) = 7) ∧
     (k8 r (z5 r a k (i + 1)).fst = [3, 6, k] → Fz r (r.symm (r.symm (z5 r a k (i + 1)))) = 6) ∧
     (k8 r (z5 r a k (i + 1)).fst = [3, 3, 3, k] → Fz r (r.symm (r.symm (z5 r a k (i + 1)))) = 3) := by
  intro i hi3
  have hs := v9 r a k hka hk0 (i + 1)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hd3 : Nat.card (G.neighborSet (z5 r a k (i + 1)).fst) = 3 := by rw [← v6 r, h]; rfl
    have hrs2 : r.symm (r.symm (z5 r a k (i + 1))) = r (z5 r a k (i + 1)) := by
      apply r.injective; apply r.injective
      rw [apply_symm_apply, apply_symm_apply]; exact (w3 r hr _ hd3).1.symm
    rw [hrs2, hs.2.1]
    rcases hS_sides (i + 1) (mem_filter.mpr ⟨mem_univ _, h⟩) with ⟨_, h7⟩ | ⟨h7, _⟩
    · exact h7
    · rw [add_sub_cancel_right] at h7; omega
  · have hd3 : Nat.card (G.neighborSet (z5 r a k (i + 1)).fst) = 3 := by rw [← v6 r, h]; rfl
    have hrs2 : r.symm (r.symm (z5 r a k (i + 1))) = r (z5 r a k (i + 1)) := by
      apply r.injective; apply r.injective
      rw [apply_symm_apply, apply_symm_apply]; exact (w3 r hr _ hd3).1.symm
    rw [hrs2, hs.2.1]
    rcases h36_sides (i + 1) h with ⟨_, h6⟩ | ⟨h6, _⟩
    · exact h6
    · rw [add_sub_cancel_right] at h6; omega
  · have hd4 : Nat.card (G.neighborSet (z5 r a k (i + 1)).fst) = 4 := by rw [← v6 r, h]; rfl
    have hrs2 : r.symm (r.symm (z5 r a k (i + 1))) = r (r (z5 r a k (i + 1))) := by
      apply r.injective; apply r.injective
      rw [apply_symm_apply, apply_symm_apply]; exact (u1 r hr _ hd4).1.symm
    rw [hrs2]
    have hp := Z8 r hr (z5 r a k (i + 1)) hd4; rw [h, hs.1] at hp
    have hm : Fz r (r (r (z5 r a k (i + 1)))) ∈ ([3, 3, 3, k] : List ℕ) := hp.mem_iff.mpr (by simp)
    have hne : Fz r (r (r (z5 r a k (i + 1)))) ≠ k := by
      intro he
      have hc : 2 ≤ ([k, Fz r (r (z5 r a k (i + 1))), Fz r (r (r (z5 r a k (i + 1)))), Fz r (r.symm (z5 r a k (i + 1)))] : List ℕ).count k := by
        rw [he]; simp [List.count_cons]; omega
      rw [← hp.count_eq] at hc; rcases hk40 with rfl | rfl <;> simp at hc
    simp only [mem_cons, not_mem_nil, or_false] at hm; rcases hm with h' | h' | h' | h' <;> omega
 by_cases hex36 : ∃ j : ZMod k, k8 r (z5 r a k j).fst = [3, 6, k]
 · obtain ⟨j, hj36⟩ := hex36
   have htri_1 : ∃ i0 : ZMod k, 1 / 84 ≤ w9 r (z5 r a k i0) := by
     rcases h36_sides j hj36 with ⟨h3, _⟩ | ⟨_, h3⟩
     · refine ⟨j - 1, ?_⟩
       unfold w9; rw [if_pos (show Fz r (z5 r a k (j - 1)).symm = 3 from h3)]
       have hap := j5 r (z5 r a k (j - 1)) h3
       have hfr6 : Fz r (r ((Fp r) ((Fp r) (z5 r a k (j - 1)).symm))) = 6 := by
         rw [hap.2.2.2.2, m0 hka hk0 (j - 1), sub_add_cancel]
         simpa [sub_add_cancel] using (h3_opp_R (j - 1) h3).2.1 (by simpa [sub_add_cancel] using hj36)
       have hfl : Fz r (r.symm ((Fp r) ((Fp r) (z5 r a k (j - 1)).symm))) = 3 ∨
           Fz r (r.symm ((Fp r) ((Fp r) (z5 r a k (j - 1)).symm))) = 6 ∨
           Fz r (r.symm ((Fp r) ((Fp r) (z5 r a k (j - 1)).symm))) = 7 := by
         rw [hap.2.2.2.1]
         rcases hall3 (j - 1) with h | h | h
         · right; right; exact (h3_opp_L (j - 1) h3).1 h
         · left; exact (h3_opp_L (j - 1) h3).2.2 h
         · right; left; exact (h3_opp_L (j - 1) h3).2.1 h
       exact Y7 r hr hmin hf hmax hk _ hap.1 (Or.inr ⟨hfr6, hfl⟩)
     · refine ⟨j, ?_⟩
       unfold w9; rw [if_pos (show Fz r (z5 r a k j).symm = 3 from h3)]
       have hap := j5 r (z5 r a k j) h3
       have hfl6 : Fz r (r.symm ((Fp r) ((Fp r) (z5 r a k j).symm))) = 6 := by
         rw [hap.2.2.2.1]; exact (h3_opp_L j h3).2.1 hj36
       have hfr : Fz r (r ((Fp r) ((Fp r) (z5 r a k j).symm))) = 3 ∨
           Fz r (r ((Fp r) ((Fp r) (z5 r a k j).symm))) = 6 ∨
           Fz r (r ((Fp r) ((Fp r) (z5 r a k j).symm))) = 7 := by
         rw [hap.2.2.2.2, m0 hka hk0 j]
         rcases hall3 (j + 1) with h | h | h
         · right; right; exact (h3_opp_R j h3).1 h
         · left; exact (h3_opp_R j h3).2.2 h
         · right; left; exact (h3_opp_R j h3).2.1 h
       exact Y7 r hr hmin hf hmax hk _ hap.1 (Or.inl ⟨hfl6, hfr⟩)
   obtain ⟨i0, hi0⟩ := htri_1
   have htri_sum : 1 / 84 ≤ ∑ i : ZMod k, w9 r (z5 r a k i) := by
     have h1 : w9 r (z5 r a k i0) ≤ ∑ i : ZMod k, w9 r (z5 r a k i) :=
       single_le_sum (fun i _ => v7 r (z5 r a k i)) (mem_univ i0)
     linarith
   rcases hk40 with rfl | rfl <;>
     (rw [hS26, hRk] at hdir_base; unfold ex37 ex333 at hdir_base; norm_num at hdir_base; linarith)
 push Not at hex36
 have hR_333 : ∀ i ∈ R, k8 r (z5 r a k i).fst = [3, 3, 3, k] := fun i hi =>
   (hR2 i hi).resolve_right (hex36 i)
 have hR_sides : ∀ i ∈ R, z0 r a k (i - 1) = 3 ∧ z0 r a k i = 3 ∧
     Nat.card (G.neighborSet (z5 r a k i).fst) = 4 ∧ Fz r (r (r (z5 r a k i))) = 3 := by
  intro i hi
  have hfv := hR_333 i hi
  rcases z9 r hr hmin hf hmax hk a k hka (by omega) i with ⟨hd4, hs1, hs2, _⟩ | ⟨hd3, _, _⟩
  · exact ⟨hs1, hs2, hd4, (h3_opp_L i hs2).2.2 hfv⟩
  · exfalso; have hl : (k8 r (z5 r a k i).fst).length = 3 := by rw [v6]; exact hd3
    rw [hfv] at hl; simp at hl
 let BL := univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ R ∧ i - 1 ∈ S)
 let BR := univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ R ∧ i + 2 ∈ S)
 let B := BL ∪ BR
 have hB_tri : ∀ i ∈ B, 1 / 168 ≤ w9 r (z5 r a k i) := by
  intro i hi
  rw [mem_union] at hi
  rcases hi with hL | hR
  · obtain ⟨hiR, hi1R, him1S⟩ := (mem_filter.mp hL).2
    have ⟨hi3L, hi3R, hd4_i, hopp_i⟩ := hR_sides i hiR
    have ⟨_, _, _, hopp_i1⟩ := hR_sides (i + 1) hi1R
    unfold w9; rw [if_pos (show Fz r (z5 r a k i).symm = 3 from hi3R)]
    set p := Fp r
    set eL := z5 r a k (i - 1); set e1 := z5 r a k i; set e2 := z5 r a k (i + 1)
    set dL := p (p eL.symm); set dC := p (p e1.symm)
    have hpeL : p eL = e1 := by
      have := m0 hka hk0 (i - 1); rw [sub_add_cancel] at this; exact this
    have hpe1 : p e1 = e2 := m0 hka hk0 i
    have hapL := j5 r eL hi3L
    have hapC := j5 r e1 hi3R
    have hfl_C : Fz r (r.symm dC) = 3 := by rw [hapC.2.2.2.1]; exact hopp_i
    have hfr_C : Fz r (r dC) = 3 := by
      rw [hapC.2.2.2.2, hpe1]; exact (h3_opp_R i hi3R).2.2 (hR_333 (i + 1) hi1R)
    have hfl_L : Fz r (r.symm dL) = 7 := by
      rw [hapL.2.2.2.1]; exact (h3_opp_L (i - 1) hi3L).1 (mem_filter.mp him1S).2
    have hfr_L : Fz r (r dL) = 3 := by
      rw [hapL.2.2.2.2, hpeL]
      simpa [e1, sub_add_cancel] using (h3_opp_R (i - 1) hi3L).2.2 (by simpa [sub_add_cancel] using hR_333 i hiR)
    have heM_eq : dL.symm = r (r e1) := by
      have hpdL : p dL = eL.symm := by
        have := congrArg SimpleGraph.Dart.symm hapL.2.1; simpa using this
      have h1 : r dL.symm = eL.symm := by rw [← z7]; exact hpdL
      have h2 : r eL.symm = e1 := by rw [← z7]; exact hpeL
      have h3 : r (r dL.symm) = e1 := by rw [h1, h2]
      have hper := (u1 r hr e1 hd4_i).1
      apply r.injective; apply r.injective; rw [h3]; exact hper.symm
    have hpeM : p (r (r e1)) = r dL := by rw [← heM_eq, z7, symm_symm]
    have h3M : Fz r (r (r e1)) = 3 := hopp_i
    have hppM : p (p (r (r e1))) = (r e1).symm := by
      have hper3 : p (p (p (r (r e1)))) = r (r e1) := by
        simpa [iterate_succ, iterate_zero] using (u0 r h3M).1
      have h1 : r (p (p (r (r e1)))).symm = r (r e1) := by rw [← z7]; exact hper3
      have h2 : (p (p (r (r e1)))).symm = r e1 := r.injective h1
      have := congrArg SimpleGraph.Dart.symm h2; simpa using this
    have hbridge : (r dL).symm = r.symm (r.symm dC) := by
      have h1 : p (r dL) = r.symm dC := by rw [← hpeM, hppM, ← hapC.2.2.1]
      have h2 : r (r dL).symm = r.symm dC := by rw [← z7]; exact h1
      exact (Equiv.eq_symm_apply r).mpr h2
    have hfs_bridge : Fz r (r.symm (r.symm dC)) = Fz r (r (r dL)) := by
      rw [← hbridge]
      have := w5 r (r dL).symm
      rw [z7, symm_symm] at this; exact this.symm
    have h4th := (W2 r hr hmin hf hmax hk dL hapL.1 (Or.inl ⟨hfl_L, hfr_L⟩)).1
    rw [← hfs_bridge] at h4th
    exact Y0 r hr hmin hf hmax hk dC hapC.1 hfl_C hfr_C (Or.inr h4th)
  · obtain ⟨hiR, hi1R, hi2S⟩ := (mem_filter.mp hR).2
    have ⟨_, hi3R, _, hopp_i⟩ := hR_sides i hiR
    have ⟨_, hi13R, hd4_i1, hopp_i1⟩ := hR_sides (i + 1) hi1R
    unfold w9; rw [if_pos (show Fz r (z5 r a k i).symm = 3 from hi3R)]
    set p := Fp r
    set e1 := z5 r a k i; set e2 := z5 r a k (i + 1)
    set dC := p (p e1.symm); set dR := p (p e2.symm)
    have hpe1 : p e1 = e2 := m0 hka hk0 i
    have hpe2 : p e2 = z5 r a k (i + 2) := by
      have := m0 hka hk0 (i + 1); rw [show i + 1 + 1 = i + 2 by ring] at this; exact this
    have hapC := j5 r e1 hi3R
    have hapR := j5 r e2 hi13R
    have hfl_C : Fz r (r.symm dC) = 3 := by rw [hapC.2.2.2.1]; exact hopp_i
    have hfr_C : Fz r (r dC) = 3 := by
      rw [hapC.2.2.2.2, hpe1]; exact (h3_opp_R i hi3R).2.2 (hR_333 (i + 1) hi1R)
    have hfl_R : Fz r (r.symm dR) = 3 := by rw [hapR.2.2.2.1]; exact hopp_i1
    have hfr_R : Fz r (r dR) = 7 := by
      rw [hapR.2.2.2.2, m0 hka hk0 (i + 1)]
      exact (h3_opp_R (i + 1) hi13R).1 (by rw [show i + 1 + 1 = i + 2 by ring]; exact (mem_filter.mp hi2S).2)
    have heM_eq : dC.symm = r (r e2) := by
      have hpdC : p dC = e1.symm := by
        have := congrArg SimpleGraph.Dart.symm hapC.2.1; simpa using this
      have h1 : r dC.symm = e1.symm := by rw [← z7]; exact hpdC
      have h2 : r e1.symm = e2 := by rw [← z7]; exact hpe1
      have h3 : r (r dC.symm) = e2 := by rw [h1, h2]
      have hper := (u1 r hr e2 hd4_i1).1
      apply r.injective; apply r.injective; rw [h3]; exact hper.symm
    have hpeM : p (r (r e2)) = r dC := by rw [← heM_eq, z7, symm_symm]
    have h3M : Fz r (r (r e2)) = 3 := hopp_i1
    have hppM : p (p (r (r e2))) = (r e2).symm := by
      have hper3 : p (p (p (r (r e2)))) = r (r e2) := by
        simpa [iterate_succ, iterate_zero] using (u0 r h3M).1
      have h1 : r (p (p (r (r e2)))).symm = r (r e2) := by rw [← z7]; exact hper3
      have h2 : (p (p (r (r e2)))).symm = r e2 := r.injective h1
      have := congrArg SimpleGraph.Dart.symm h2; simpa using this
    have hbridge : (r dC).symm = r.symm (r.symm dR) := by
      have h1 : p (r dC) = r.symm dR := by rw [← hpeM, hppM, ← hapR.2.2.1]
      have h2 : r (r dC).symm = r.symm dR := by rw [← z7]; exact h1
      exact (Equiv.eq_symm_apply r).mpr h2
    have hfs_bridge : Fz r (r (r dC)) = Fz r (r.symm (r.symm dR)) := by
      rw [← hbridge]
      have := w5 r (r dC).symm
      rw [z7, symm_symm] at this; exact this
    have h4th := (W2 r hr hmin hf hmax hk dR hapR.1 (Or.inr ⟨hfl_R, hfr_R⟩)).2
    rw [← hfs_bridge] at h4th
    exact Y0 r hr hmin hf hmax hk dC hapC.1 hfl_C hfr_C (Or.inl h4th)
 let Ends := univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ S)
 let P := univ.filter (fun i : ZMod k => i ∈ R ∧ i + 1 ∈ R)
 have hEnds_eq : Ends.card = 13 := by
  have hbij : SL.card = Ends.card := by
   apply card_bij (fun j _ => j - 1)
   · intro j hjL
     have ⟨hjS, hj7⟩ := (mem_filter.mp hjL).2
     have hj3 : z0 r a k (j - 1) = 3 := by rcases hS_sides j hjS with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
     have hjm1R : j - 1 ∈ R := by
       apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
       intro hS'
       have hjm1S : j - 1 ∈ S := mem_filter.mpr ⟨mem_univ _, hS'⟩
       have hjm1SR : j - 1 ∈ SR := by
         apply mem_filter.mpr; refine ⟨mem_univ _, hjm1S, ?_⟩
         rcases hS_sides (j - 1) hjm1S with ⟨_, h7⟩ | ⟨h7, _⟩ <;> omega
       have hinA : j - 1 ∈ A := mem_filter.mpr ⟨mem_univ _, hjm1SR, by rwa [sub_add_cancel]⟩
       rw [hAempty] at hinA; exact Finset.notMem_empty _ hinA
     exact mem_filter.mpr ⟨mem_univ _, hjm1R, by rwa [sub_add_cancel]⟩
   · intro i _ j _ h; linear_combination h
   · intro i hiE
     have ⟨hiR, hi1S⟩ := (mem_filter.mp hiE).2
     have hi3 := (hR_sides i hiR).2.1
     refine ⟨i + 1, mem_filter.mpr ⟨mem_univ _, hi1S, ?_⟩, add_sub_cancel_right i 1⟩
     rcases hS_sides (i + 1) hi1S with ⟨_, h7⟩ | ⟨h7, _⟩
     · exact h7
     · rw [add_sub_cancel_right] at h7; omega
  omega
 have hP_card : P.card = R.card - 13 := by
  have hd : Disjoint P Ends := by
   rw [disjoint_left]; intro i h1 h2
   exact disjoint_left.mp hSR_disj (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hu : P ∪ Ends = R := by
   ext i; simp only [P, Ends, mem_union, mem_filter, mem_univ, true_and]
   constructor
   · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
   · intro hiR; by_cases h1 : i + 1 ∈ S
     · right; exact ⟨hiR, h1⟩
     · left; refine ⟨hiR, mem_filter.mpr ⟨mem_univ _, fun h => h1 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩⟩
  have := card_union_of_disjoint hd
  rw [hu, hEnds_eq] at this; omega
 have htri_B : (B.card : ℚ) * (1 / 168) ≤ ∑ i : ZMod k, w9 r (z5 r a k i) := by
  have h1 : ∑ i ∈ B, w9 r (z5 r a k i) ≤ ∑ i : ZMod k, w9 r (z5 r a k i) :=
   Finset.sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun i _ _ => v7 r _)
  have h2 : (B.card : ℚ) * (1 / 168) ≤ ∑ i ∈ B, w9 r (z5 r a k i) := by
   have := sum_le_sum hB_tri; rwa [sum_const, nsmul_eq_mul] at this
  linarith
 have hSne : S.Nonempty := card_pos.mp (by omega)
 have hB_ge := e0 hk0 S R hSR_disj hSR_union hSne (show 1 ≤ P.card by omega)
 rcases hk40 with rfl | rfl
 · have hBq : (1 : ℚ) ≤ B.card := by exact_mod_cast hB_ge.1
   rw [hS26, hRk] at hdir_base; unfold ex37 ex333 at hdir_base; norm_num at hdir_base; linarith
 · have hBq : (2 : ℚ) ≤ B.card := by exact_mod_cast hB_ge.2 (show 2 ≤ P.card by omega)
   rw [hS26, hRk] at hdir_base; unfold ex37 ex333 at hdir_base; norm_num at hdir_base; linarith
private lemma W4 [DecidableRel G.Adj] (r : EP G.Dart)
  (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hmin : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ Fz r d) (hmax : ∀ d, Fz r d ≤ 105)
  (hk : ∀ v, 0 < Kv r v)
  (hno11 : ∀ v, k8 r v ≠ [3, 3, 4, 11])
  (a d0 : G.Dart) (hsc : (Fp r).SameCycle a d0) (hneg : y5 r d0 < 0) :
  0 < k9 r a := by
 have hface_eq : k9 r a = k9 r d0 := by
  unfold k9
  apply sum_congr
  · ext e; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => hsc.symm.trans h, fun h => hsc.trans h⟩
  · intro _ _; rfl
 rw [hface_eq]
 generalize hkd0 : Fz r d0 = k
 have hk0 : 0 < k := by have := hf d0; omega
 have : NeZero k := ⟨by omega⟩
 have hex : ∃ i0 : ZMod k, y5 r (z5 r d0 k i0) < 0 := ⟨0, by simpa [z5] using hneg⟩
 set L := k8 r d0.fst
 have hLs : L.Pairwise (· ≤ ·) := k3 r d0.fst
 have hlen : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by
  rw [v6]; have := hmin d0.fst; have := k7 r hf hk d0.fst; omega
 have hge : ∀ x ∈ L, 3 ≤ x := fun x hx => by
  obtain ⟨d, _, rfl⟩ := (v4 r d0.fst x).mp hx; exact hf d
 have hle : ∀ x ∈ L, x ≤ 105 := fun x hx => by
  obtain ⟨d, _, rfl⟩ := (v4 r d0.fst x).mp hx; exact hmax d
 have hpos : 0 < z4 L := by rw [← z8]; exact hk d0.fst
 have hdef : z4 L < 1 / 105 := by
  by_contra h
  have hnn := j7 (L := L) (by linarith) (Fz r d0)
  unfold y5 at hneg; linarith
 have hdw_pos : 0 < u5 L k := by
  unfold y5 y6 at hneg
  rw [hkd0] at hneg
  by_contra h
  have h0 : u5 L k = 0 := le_antisymm (by linarith) (e9 L k)
  rw [h0, zero_mul] at hneg; linarith
 obtain ⟨a1, b1, c1, hL, hcas⟩ := m3 hLs hlen hge hle (hno11 d0.fst) hpos hdef
 have hkm : k ∈ L := (v4 r d0.fst k).mpr ⟨d0, rfl, hkd0⟩
 rw [hL] at hkm hdw_pos
 rcases hcas with ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc1, hc2⟩ | ⟨rfl, rfl, hc | hc⟩ |
     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc | hc⟩ | ⟨rfl, rfl, hc | hc | hc⟩ |
     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
 · have hkc : k = c1 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; have h0 : u5 [3, 7, c1] 3 = 0 := by interval_cases c1 <;> norm_num [u5, k2, inL, u3]
      linarith
    · exfalso; have h0 : u5 [3, 7, c1] 7 = 0 := by interval_cases c1 <;> norm_num [u5, k2, inL, u3]
      linarith
    · rfl
   subst hkc
   by_cases h40 : k = 40 ∨ k = 41
   · by_cases hc25 : (univ.filter (fun e : G.Dart => (Fp r).SameCycle d0 e ∧ k8 r e.fst = [3, 7, k])).card ≤ 25
     · exact K2 r hr hmin hf hmax hk d0 k hkd0 h40 hc25
     · exact q5 r hr hmin hf hmax hk d0 k hkd0 h40 (by omega)
   · exact K3 r hr hmin hf hmax hk d0 k hkd0 hc1 (by omega) hex
 · have hkc : k = c1 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; have h0 : u5 [3, 8, c1] 3 = 0 := by interval_cases c1 <;> norm_num [u5, k2, inL, u3]
      linarith
    · exfalso; have h0 : u5 [3, 8, c1] 8 = 0 := by interval_cases c1 <;> norm_num [u5, k2, inL, u3]
      linarith
    · rfl
   subst hkc; exact K4 r hr hmin hf hmax hk d0 k hkd0 hc1 hc2
 · subst hc
   have hkc : k = 16 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · rfl
   subst hkc; exact Y9 r hr hmin hf hmax hk d0 16 hkd0 (Or.inl rfl) hex
 · subst hc
   have hkc : k = 17 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · rfl
   subst hkc; exact Y9 r hr hmin hf hmax hk d0 17 hkd0 (Or.inr rfl) hex
 · have hkc : k = 14 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · rfl
   subst hkc; exact b9 r hr hmin hf hmax hk d0 hkd0
 · subst hc
   have hkc : k = 12 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · rfl
   subst hkc; exact b4 r hr hmin hf hmax hk d0 hkd0
 · subst hc
   have hkc : k = 13 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · rfl
   subst hkc; exact b7 r hr hmin hf hmax hk hno11 d0 hkd0 hex
 · subst hc
   have hkc : k = 5 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5] at hdw_pos
    · rfl
    · exfalso; norm_num [u5] at hdw_pos
   subst hkc; exact Y5 r hr hmin hf hmax hk hno11 d0 hkd0 hex
 · subst hc
   have hkc : k = 5 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5] at hdw_pos
    · rfl
    · exfalso; norm_num [u5] at hdw_pos
   subst hkc; exact Y5 r hr hmin hf hmax hk hno11 d0 hkd0 hex
 · subst hc
   have hkc : k = 5 ∨ k = 19 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5] at hdw_pos
    · left; rfl
    · right; rfl
   rcases hkc with rfl | rfl
   · exact Y5 r hr hmin hf hmax hk hno11 d0 hkd0 hex
   · exact b6 r hr hmin hf hmax hk d0 hkd0 hex
 · have hkc : k = 11 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · rfl
   subst hkc; exact b8 r hr hmin hf hmax hk hno11 d0 hkd0 hex
 · have hkc : k = 9 := by
    simp only [mem_cons, not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · exfalso; norm_num [u5, k2, inL, u3] at hdw_pos
    · rfl
   subst hkc; exact c3 r hr hmin hf hmax hk hno11 d0 hkd0 hex
open scoped Classical in
private theorem main_H4 {n : ℕ} (G : SimpleGraph (Fin n)) (hp : IsPCC G) (hn210 : 210 ≤ n)
  (r : Equiv.Perm G.Dart) (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
  (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) :
  let vec (v : Fin n) := (((Finset.univ.filter fun e : G.Dart => e.fst = v).val.map (faceSize r)).sort (· ≤ ·))
  ¬ (∃ v, vec v = [3,3,4,11]) → ¬ (∃ a : G.Dart, (faceSize r a = 40 ∨ faceSize r a = 41) ∧
    26 ≤ (Finset.univ.filter (fun e : G.Dart =>
      (faceSuccessor r).SameCycle a e ∧ vec e.fst = [3,7,faceSize r a])).card) := by
 classical
 intro vec hno11 ⟨a, ha40, hcrowd⟩
 have hfv_eq : ∀ v : Fin n, k8 r v = vec v := fun _ => rfl
 have hno11' : ∀ v : Fin n, k8 r v ≠ [3, 3, 4, 11] := fun v hv => hno11 ⟨v, (hfv_eq v).symm.trans hv⟩
 have hmax : ∀ d : G.Dart, faceSize r d ≤ 105 := fun d => (d9 G hp r hr he hf hk d).trans (by omega)
 have hcrowd' : 26 ≤ (Finset.univ.filter (fun e : G.Dart =>
     (faceSuccessor r).SameCycle a e ∧ k8 r e.fst = [3, 7, faceSize r a])).card := by
   have hce : (Finset.univ.filter (fun e : G.Dart =>
       (faceSuccessor r).SameCycle a e ∧ k8 r e.fst = [3, 7, faceSize r a])).card =
     (Finset.univ.filter (fun e : G.Dart =>
       (faceSuccessor r).SameCycle a e ∧ vec e.fst = [3, 7, faceSize r a])).card := by
     apply Finset.card_bij (fun e _ => e)
     · intro e he'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
       rw [← hfv_eq]; exact he'
     · intro _ _ _ _ h; exact h
     · intro e he'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
       exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1, (hfv_eq e.fst).trans he'.2⟩, rfl⟩
   omega
 have hpos_a : 0 < k9 r a :=
   q5 r hr hp.2.1 hf hmax hk a (faceSize r a) rfl ha40 hcrowd'
 let p := faceSuccessor r
 let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
 let q : G.Dart → Q := Quotient.mk _
 let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
 let : Fintype Q := Fintype.ofFinite _
 have hfiber : ∀ b : G.Dart, ∑ d ∈ Finset.univ.filter (fun e : G.Dart => q e = q b), y0 r d = k9 r b := by
   intro b; unfold k9
   apply Finset.sum_congr
   · ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
     exact ⟨fun h => (Quotient.exact h).symm, fun h => (Quotient.sound h).symm⟩
   · intro _ _; rfl
 have hsum_faces : ∑ σ : Q, ∑ d ∈ Finset.univ.filter (fun e : G.Dart => q e = σ), y0 r d = ∑ e : G.Dart, y0 r e :=
   Finset.sum_fiberwise Finset.univ q (y0 r)
 have hface_nn : ∀ σ : Q, 0 ≤ ∑ d ∈ Finset.univ.filter (fun e : G.Dart => q e = σ), y0 r d := by
   intro σ; obtain ⟨b, rfl⟩ := Quotient.mk_surjective σ
   rw [hfiber b]
   by_cases hneg : ∃ d0 : G.Dart, p.SameCycle b d0 ∧ y5 r d0 < 0
   · obtain ⟨d0, hsc, hd0⟩ := hneg
     exact (W4 r hr hp.2.1 hf hmax hk hno11' b d0 hsc hd0).le
   · push Not at hneg
     unfold k9
     apply Finset.sum_nonneg
     intro d hd
     have hsc := (Finset.mem_filter.mp hd).2
     unfold y0; linarith [hneg d hsc, v7 r d]
 have hsum_pos : 0 < ∑ e : G.Dart, y0 r e := by
   rw [← hsum_faces]
   have hle : ∑ d ∈ Finset.univ.filter (fun e : G.Dart => q e = q a), y0 r d ≤
       ∑ σ : Q, ∑ d ∈ Finset.univ.filter (fun e : G.Dart => q e = σ), y0 r d :=
     Finset.single_le_sum (fun σ _ => hface_nn σ) (Finset.mem_univ (q a))
   rw [hfiber a] at hle; linarith
 have hsum_ub := a9 r hp.2.1 he hf hmax hk hno11'
 have hnq : (210 : ℚ) ≤ n := by exact_mod_cast hn210
 linarith
end FaceCharges
end OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H4
theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1.H4 := by
  intro n G hp hn210 r hr he hf hk
  exact OMA.P_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1_H4.main_H4
    G hp hn210 r hr he hf hk
