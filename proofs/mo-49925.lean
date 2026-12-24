import OMAStatements.S_mo_49925

open OMA.S_mo_49925
open Finset
open scoped BigOperators

namespace OMA.P_mo_49925

abbrev I := Finset (Fin 6)

def signZ (a b : I) : ℤ :=
  if ((a ×ˢ b).filter fun p => p.2 < p.1).card % 2 = 0 then 1 else -1

def c (a b : I) : ℤ := if Disjoint a b then signZ a b else 0

lemma basisW (a b : I) : wedge (eBasis a) (eBasis b) = (c a b : ℝ) • eBasis (a ∪ b) := by
  funext s
  by_cases h : a ⊆ s
  · rw [wedge, Finset.sum_eq_single a]
    · have he : s \ a = b ↔ Disjoint a b ∧ a ∪ b = s := by
        constructor
        · intro hh
          rw [← hh]
          refine ⟨Finset.disjoint_left.mpr ?_, Finset.union_sdiff_of_subset h⟩
          intro i hi hj
          exact (Finset.mem_sdiff.mp hj).2 hi
        · rintro ⟨hd, rfl⟩
          exact Finset.union_sdiff_cancel_left hd
      have hsg : shuffleSign a b = (signZ a b : ℝ) := by
        unfold shuffleSign signZ
        split_ifs <;> norm_num
      by_cases hd : Disjoint a b
      · by_cases hu : a ∪ b = s
        · have hb := he.mpr ⟨hd, hu⟩
          simp [eBasis, hb, c, hd, hu, hsg]
        · have hb : s \ a ≠ b := fun hh => hu (he.mp hh).2
          simp [eBasis, hb, c, hd, Ne.symm hu]
      · have hb : s \ a ≠ b := fun hh => hd (he.mp hh).1
        simp [eBasis, hb, c, hd]
    · intro x hx hxa
      simp [eBasis, hxa]
    · simp [h]
  · have hz : wedge (eBasis a) (eBasis b) s = 0 := by
      unfold wedge
      apply Finset.sum_eq_zero
      intro x hx
      have hn : x ≠ a := by rintro rfl; exact h (mem_powerset.mp hx)
      simp [eBasis, hn]
    rw [hz]
    have hn : s ≠ a ∪ b := by rintro rfl; exact h Finset.subset_union_left
    simp [eBasis, hn]

noncomputable def wL (b : Form6) : Form6 →ₗ[ℝ] Form6 where
  toFun a := wedge a b
  map_add' a a' := by
    funext s
    simp only [wedge, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  map_smul' r a := by
    funext s
    simp only [wedge, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring

noncomputable def wR (a : Form6) : Form6 →ₗ[ℝ] Form6 where
  toFun b := wedge a b
  map_add' b b' := by
    funext s
    simp only [wedge, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  map_smul' r b := by
    funext s
    simp only [wedge, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring

noncomputable def dL : Form6 →ₗ[ℝ] Form6 where
  toFun := dNil
  map_add' a b := by
    funext s
    simp [dNil, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    funext s
    simp [dNil, mul_assoc, Finset.mul_sum]

lemma decomp (a : Form6) : a = ∑ t : I, a t • eBasis t := by
  funext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eBasis]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b hb hbs
    simp [Ne.symm hbs]
  · simp

lemma linear_basis {V : Type} [AddCommMonoid V] [Module ℝ V]
    (f : Form6 →ₗ[ℝ] V) (a : Form6) : f a = ∑ t : I, a t • f (eBasis t) := by
  conv_lhs => rw [decomp a]
  simp

def u4 (t : I) : I := {0, 1} ∪ t.erase 4
def u5 (t : I) : I := {0, 2} ∪ t.erase 5
def q4 (t : I) : ℤ :=
  if 4 ∈ t then (if (t.filter fun j => j < 4).card % 2 = 0 then 1 else -1) *
    c {0, 1} (t.erase 4) else 0
def q5 (t : I) : ℤ :=
  if 5 ∈ t then (if (t.filter fun j => j < 5).card % 2 = 0 then 1 else -1) *
    c {0, 2} (t.erase 5) else 0

def D (t s : I) : ℤ :=
  (if s = u4 t then q4 t else 0) + (if s = u5 t then q5 t else 0)

lemma db (t : I) : dL (eBasis t) = (q4 t : ℝ) • eBasis (u4 t) + (q5 t : ℝ) • eBasis (u5 t) := by
  funext s
  change dNil (eBasis t) s = _
  have h : dNil (eBasis t) s = dBasis t s := by
    unfold dNil
    rw [Finset.sum_eq_single t]
    · simp [eBasis]
    · intro x hx hxt
      simp [eBasis, hxt]
    · simp
  rw [h]
  simp only [dBasis, basisW, q4, q5, u4, u5, Int.cast_ite, Int.cast_mul, Int.cast_one,
    Int.cast_neg, Int.cast_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

lemma dval (t s : I) : dL (eBasis t) s = (D t s : ℝ) := by
  rw [db]
  simp [D, eBasis]

def B (a b p : I) : ℤ := c a b * c (a ∪ b) p

lemma triple (a b p : I) :
    wedge (wedge (eBasis a) (eBasis b)) (eBasis p) Finset.univ =
      (if a ∪ b ∪ p = Finset.univ then (B a b p : ℝ) else 0) := by
  rw [basisW]
  change wL (eBasis p) ((c a b : ℝ) • eBasis (a ∪ b)) Finset.univ = _
  rw [map_smul]
  change (c a b : ℝ) * wedge (eBasis (a ∪ b)) (eBasis p) Finset.univ = _
  rw [basisW]
  simp [B, eBasis, eq_comm]

def bt (a b : I) : ℤ :=
  (if a ∪ b ∪ {0,1} = Finset.univ then B a b {0,1} else 0) +
  (if a ∪ b ∪ {2,3} = Finset.univ then B a b {2,3} else 0) +
  (if a ∪ b ∪ {4,5} = Finset.univ then B a b {4,5} else 0)

def bn (a b : I) : ℤ :=
  (if a ∪ b ∪ {0,5} = Finset.univ then B a b {0,5} else 0) +
  (if a ∪ b ∪ {1,4} = Finset.univ then B a b {1,4} else 0) +
  (if a ∪ b ∪ {2,3} = Finset.univ then B a b {2,3} else 0)

noncomputable def evalTop : Form6 →ₗ[ℝ] ℝ := LinearMap.proj Finset.univ
noncomputable def pairL (b w : Form6) : Form6 →ₗ[ℝ] ℝ :=
  evalTop.comp ((wL w).comp (wL b))
noncomputable def pairR (a w : Form6) : Form6 →ₗ[ℝ] ℝ :=
  evalTop.comp ((wL w).comp (wR a))

lemma btval (a b : I) : pairL (eBasis b) omegaTorus (eBasis a) = (bt a b : ℝ) := by
  change wR (wedge (eBasis a) (eBasis b)) omegaTorus Finset.univ = _
  rw [omegaTorus, map_add, map_add]
  simp only [Pi.add_apply]
  change wedge (wedge (eBasis a) (eBasis b)) (eBasis {0,1}) Finset.univ + _ + _ = _
  rw [triple]
  simp only [wR, LinearMap.coe_mk, AddHom.coe_mk, triple, bt, Int.cast_add, Int.cast_ite, Int.cast_zero]

lemma bnval (a b : I) : pairR (eBasis a) omegaNil (eBasis b) = (bn a b : ℝ) := by
  change wR (wedge (eBasis a) (eBasis b)) omegaNil Finset.univ = _
  rw [omegaNil, map_add, map_add]
  simp only [Pi.add_apply]
  change wedge (wedge (eBasis a) (eBasis b)) (eBasis {0,5}) Finset.univ + _ + _ = _
  rw [triple]
  simp only [wR, LinearMap.coe_mk, AddHom.coe_mk, triple, bn, Int.cast_add, Int.cast_ite, Int.cast_zero]

def special (s : I) : Prop := s = {0,1} ∨ s = {2,3} ∨ s = {4,5}
instance (s : I) : Decidable (special s) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
def inv (s t : I) : ℤ :=
  if special s then (if special t then if s = t then -1 else 1 else 0)
  else 2 * bt s t

def pairs : Finset I := Finset.univ.filter (fun t => t.card = 2)

set_option maxHeartbeats 0 in
lemma invcheck : ∀ s t : I, s.card = 2 → t.card = 2 →
    (∑ u ∈ pairs, inv s u * bt t u) = if s = t then 2 else 0 := by decide +kernel

set_option maxHeartbeats 0 in
lemma ddcheck : ∀ t s : I, q4 t * D (u4 t) s + q5 t * D (u5 t) s = 0 := by decide +kernel
set_option maxHeartbeats 0 in
lemma stokescheck : ∀ t : I, D t Finset.univ = 0 := by decide +kernel
set_option maxHeartbeats 0 in
lemma nilcheck : ∀ t : I, bn {1,2} t = -D t {0,1,3} := by decide +kernel

lemma torusND (a : Form6) (ha : isDeg 2 a)
    (h : ∀ b : Form6, isDeg 2 b → wedge (wedge a b) omegaTorus Finset.univ = 0) : a = 0 := by
  have hb (t : I) (ht : t.card = 2) : isDeg 2 (eBasis t) := by
    intro s hs
    simp [eBasis, show s ≠ t by rintro rfl; contradiction]
  have row (u : I) (hu : u ∈ pairs) : ∑ t ∈ pairs, a t * (bt t u : ℝ) = 0 := by
    have H := h (eBasis u) (hb u (mem_filter.mp hu).2)
    change pairL (eBasis u) omegaTorus a = 0 at H
    rw [linear_basis] at H
    simp only [smul_eq_mul, btval] at H
    rw [← H]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hnt
    have hn : t.card ≠ 2 := by simpa [pairs] using hnt
    simp [ha t hn]
  funext s
  change a s = 0
  by_cases hs : s.card = 2
  · have H : ∑ u ∈ pairs, (inv s u : ℝ) * (∑ t ∈ pairs, a t * (bt t u : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp [row u hu]
    simp only [Finset.mul_sum] at H
    rw [Finset.sum_comm] at H
    have hh (t : I) (ht : t ∈ pairs) :
        ∑ u ∈ pairs, (inv s u : ℝ) * (a t * (bt t u : ℝ)) = a t * (if s = t then 2 else 0) := by
      have eq : (∑ u ∈ pairs, (inv s u : ℝ) * (a t * (bt t u : ℝ))) =
          ∑ u ∈ pairs, a t * ((inv s u : ℝ) * (bt t u : ℝ)) := by
        apply Finset.sum_congr rfl
        intro u hu
        ring
      rw [eq, ← Finset.mul_sum]
      rw [show (∑ u ∈ pairs, (inv s u : ℝ) * (bt t u : ℝ)) = if s = t then 2 else 0 by
        exact_mod_cast invcheck s t hs (mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl hh] at H
    rw [Finset.sum_eq_single s] at H
    · simp at H ⊢
      linarith
    · intro t ht hts
      simp [Ne.symm hts]
    · simp [pairs, hs]
  · exact ha s hs

lemma volume_expand (w : Form6) (x y z : I)
    (h : w = eBasis x + eBasis y + eBasis z) :
    pairL w w w =
      (pairL (eBasis x) w (eBasis x) + pairL (eBasis y) w (eBasis x) + pairL (eBasis z) w (eBasis x)) +
      (pairL (eBasis x) w (eBasis y) + pairL (eBasis y) w (eBasis y) + pairL (eBasis z) w (eBasis y)) +
      (pairL (eBasis x) w (eBasis z) + pairL (eBasis y) w (eBasis z) + pairL (eBasis z) w (eBasis z)) := by
  have row (t : I) : pairL w w (eBasis t) =
      pairL (eBasis x) w (eBasis t) + pairL (eBasis y) w (eBasis t) + pairL (eBasis z) w (eBasis t) := by
    change pairR (eBasis t) w w = _
    calc
      _ = pairR (eBasis t) w (eBasis x + eBasis y + eBasis z) := congrArg (pairR (eBasis t) w) h
      _ = _ := by rw [map_add, map_add]; rfl
  calc
    _ = pairL w w (eBasis x + eBasis y + eBasis z) := congrArg (pairL w w) h
    _ = _ := by rw [map_add, map_add, row, row, row]

lemma torusVol : pairL omegaTorus omegaTorus omegaTorus = 6 := by
  rw [volume_expand omegaTorus {0,1} {2,3} {4,5} rfl]
  simp only [btval]
  exact_mod_cast (show (bt {0,1} {0,1} + bt {0,1} {2,3} + bt {0,1} {4,5}) +
    (bt {2,3} {0,1} + bt {2,3} {2,3} + bt {2,3} {4,5}) +
    (bt {4,5} {0,1} + bt {4,5} {2,3} + bt {4,5} {4,5}) = 6 by decide +kernel)

lemma nilVol : pairL omegaNil omegaNil omegaNil = 6 := by
  rw [volume_expand omegaNil {0,5} {1,4} {2,3} rfl]
  simp only [show ∀ a b : I, pairL (eBasis b) omegaNil (eBasis a) = (bn a b : ℝ) from bnval]
  exact_mod_cast (show (bn {0,5} {0,5} + bn {0,5} {1,4} + bn {0,5} {2,3}) +
    (bn {1,4} {0,5} + bn {1,4} {1,4} + bn {1,4} {2,3}) +
    (bn {2,3} {0,5} + bn {2,3} {1,4} + bn {2,3} {2,3}) = 6 by decide +kernel)

end OMA.P_mo_49925

open OMA.P_mo_49925

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_49925.main := by
  constructor
  · intro A C _ _ _ _ _ _ P hA hC
    have hi : Function.Injective P := (injective_iff_map_eq_zero P).2 (fun a h => hA a (fun c => by rw [h]; rfl))
    have hj : Function.Injective P.flip := (injective_iff_map_eq_zero P.flip).2 (fun c h => hC c (fun a => by change P.flip c a = 0; rw [h]; rfl))
    have he := LinearMap.finrank_le_finrank_of_injective hi
    have hf := LinearMap.finrank_le_finrank_of_injective hj
    change Module.finrank ℝ A ≤ Module.finrank ℝ (Module.Dual ℝ C) at he
    change Module.finrank ℝ C ≤ Module.finrank ℝ (Module.Dual ℝ A) at hf
    rw [Subspace.dual_finrank_eq] at he hf
    have hd := le_antisymm he hf
    constructor
    · intro L
      have hk (a : A) : (∀ b : A, P b (L a) = 0) ↔ L a = 0 :=
        ⟨hC (L a), fun h b => by simp [h]⟩
      refine ⟨hk, ?_⟩
      simp only [hk]
      rw [← injective_iff_map_eq_zero L]
      exact ⟨fun h => ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp h⟩, fun h => h.1⟩
    · intro P4 h4 a ha
      exact h4 a ha
  · refine ⟨⟨?_, torusND⟩, ?_⟩
    · change pairL omegaTorus omegaTorus omegaTorus ≠ 0
      rw [torusVol]
      norm_num
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        change dL (dL a) = 0
        have H (t : I) : dL (dL (eBasis t)) = 0 := by
          rw [db, map_add, map_smul, map_smul]
          funext s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dval, Pi.zero_apply]
          exact_mod_cast ddcheck t s
        change (dL.comp dL) a = 0
        simp [linear_basis (dL.comp dL) a, H]
      · intro a
        rw [show dNil a = dL a from rfl, linear_basis]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dval]
        simp [stokescheck]
      · change dL omegaNil = 0
        rw [omegaNil, map_add, map_add]
        funext s
        simp only [Pi.add_apply, dval, Pi.zero_apply]
        exact_mod_cast (show ∀ s : I, D {0,5} s + D {1,4} s + D {2,3} s = 0 by decide +kernel) s
      · change pairL omegaNil omegaNil omegaNil ≠ 0
        rw [nilVol]
        norm_num
      · intro s hs
        simp [eBasis, show s ≠ {1,2} by rintro rfl; exact hs (by decide)]
      · change dL (eBasis {1,2}) = 0
        funext s
        simp only [dval, Pi.zero_apply]
        exact_mod_cast (show ∀ s : I, D {1,2} s = 0 by decide +kernel) s
      · intro a h
        have hh := congrFun h ({1,2} : I)
        change dL a {1,2} = _ at hh
        rw [linear_basis] at hh
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dval] at hh
        have H : ∀ t : I, D t {1,2} = 0 := by decide +kernel
        simp [H, eBasis] at hh
      · change wR (eBasis {1,2}) omegaNil = dL (-eBasis {2,4,5})
        rw [omegaNil, map_add, map_add, map_neg]
        change wedge (eBasis {1,2}) (eBasis {0,5}) + wedge (eBasis {1,2}) (eBasis {1,4}) +
          wedge (eBasis {1,2}) (eBasis {2,3}) = -dL (eBasis {2,4,5})
        simp only [basisW]
        funext s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, dval, eBasis]
        exact_mod_cast (show ∀ s : I,
          c {1,2} {0,5} * (if s = ({1,2} : I) ∪ {0,5} then 1 else 0) +
          c {1,2} {1,4} * (if s = ({1,2} : I) ∪ {1,4} then 1 else 0) +
          c {1,2} {2,3} * (if s = ({1,2} : I) ∪ {2,3} then 1 else 0) =
          -D {2,4,5} s by decide +kernel) s
      · intro b hb h
        change pairR (eBasis {1,2}) omegaNil b = 0
        rw [linear_basis]
        have H := congrFun h ({0,1,3} : I)
        change dL b {0,1,3} = 0 at H
        rw [linear_basis] at H
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dval] at H
        simp only [smul_eq_mul, bnval, nilcheck, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, H, neg_zero]
