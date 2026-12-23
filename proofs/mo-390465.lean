import OMAStatements.S_mo_390465
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Cohomology of Maximal Nilpotent Subalgebras (https://mathoverflow.net/questions/390465)
-/

namespace Mathoverflow390465
private abbrev SX := @Subtype.ext
private abbrev FX := @Fin.ext
private abbrev LX := @LinearMap.ext
private abbrev PX := @Prod.ext
private abbrev EX := @Equiv.ext
private abbrev LU := @LinearMap.sum_apply
private abbrev LS := @LinearMap.smul_apply
private abbrev LC := @LinearMap.comp_apply
private abbrev LN := @LinearMap.neg_apply
private abbrev MM := @Submodule.smul_mem
private abbrev GM := @GradedMonoid.mk
private abbrev LA := @le_antisymm
private abbrev ET := @le_trans
private abbrev TR := @lt_of_le_of_lt
private abbrev SZ := @Finset.sum_eq_zero
private abbrev CL := @Finset.card_le_card
private abbrev MU := @Finset.mem_univ
private abbrev SA := @Finset.sum_add_distrib
private abbrev MA := @mul_assoc
private abbrev MS := @map_smul
private abbrev MD := @map_add
private abbrev ML := @map_mul
private abbrev MZ := @map_zero
private abbrev SM := @smul_smul
private abbrev RL := @RingQuot.liftAlgHom_mkAlgHom_apply
private abbrev CM := @Int.cast_mul
private abbrev IE := @Finset.insert_erase
private abbrev CU := @Finset.card_union_of_disjoint
private abbrev CF := @congrFun
private abbrev LG := @lt_or_gt_of_ne
private abbrev NT := @not_lt_of_ge
private abbrev M0 := @mul_zero
private abbrev M1 := @zero_mul
private abbrev M2 := @mul_one
private abbrev M3 := @one_mul
private abbrev A0 := @add_zero
private abbrev FF := @Fintype.card_fin
private abbrev CI := @Finset.card_image_of_injective
private abbrev AY := @AlternatingMap.smul_apply
private abbrev FM := @Finset.mul_sum
private abbrev FS := @Finset.sum_mul
private abbrev RP := @RootPairing.root_reflectionPerm
private abbrev RS := @RootPairing.reflection_apply_self
private abbrev WR := @RootPairing.weylGroup_apply_root
private abbrev CN := @Finset.card_insert_of_notMem
private abbrev US := @Finset.union_sdiff_of_subset
private abbrev PS := @RootPairing.reflectionPerm_self
private abbrev DL := @Finset.disjoint_left
private abbrev IU := @Finset.image_orderEmbOfFin_univ
private abbrev zD := @Finset.mem_sdiff
private abbrev zE := @Finset.mem_union_right
private abbrev zH := @Finset.mem_union_left
private abbrev zJ := @Fin.lt_def
private abbrev zL := @eq_or_lt_of_le
private abbrev zO := @Ideal.subset_span
private abbrev yA := @RootPairing.reflectionPerm
private noncomputable abbrev yB := @RootPairing.weylGroupToPerm
private lemma yM {α} [Fintype α] {a : α} {P : Prop} (h : a ∉ Finset.univ) : P := (h (MU a)).elim
private noncomputable abbrev yG := @RootPairing.weylGroup.ofIdx
private abbrev yQ := @LieAlgebra.ofAssociativeAlgebra
private abbrev yR := @LieRing.ofAssociativeRing
private abbrev yD := @AddCommGroup
private noncomputable abbrev yI := @killingForm
private abbrev RO := @Finset.range_orderEmbOfFin
private abbrev CE := @Finset.card_erase_of_mem
private abbrev z1 := @Finset.mem_filter
private abbrev z2 := @Finset.mem_union
private abbrev z3 := @Finset.mem_image
private abbrev z4 := @Finset.mem_erase
private abbrev z5 := @Finset.mem_insert
private abbrev z6 := @Finset.mem_singleton
private abbrev z7 := @Finset.mem_image_of_mem
private abbrev z8 := @Submodule.subset_span
open Equiv (Perm ofBijective)
open Fin (last castAdd natAdd mk_lt_mk)
open Module (finrank finBasis Basis)
open Function (Injective Bijective)
open DirectSum (toModule toModule_lof lof lof_eq_of of_mul_of component)
open RingQuot (mkAlgHom mkAlgHom_rel liftAlgHom liftAlgHom_mkAlgHom_apply)
open Submodule (liftQ)
open Submodule.Quotient (mk_eq_zero)
open List (finRange)
open Finset (sum_congr sum_add_distrib)
open Nat (lt_succ_self)
open Or (inl inr)
open Ideal.Quotient (eq_zero_iff_mem mkₐ liftₐ algHom_ext)
open Algebra (adjoin subset_adjoin)
open Fin (val_castSucc)
open Units (val_one)
open scoped DirectSum
universe u v
abbrev Cochain (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] (p : ℕ) :
    Type (max u v) := L [⋀^Fin p]→ₗ[K] K
def ceArg {L : Type v} [Bracket L L] {p : ℕ} (r s : Fin (p + 1)) (x : Fin (p + 2) → L) :
    Fin (p + 1) → L :=
  Fin.cases ⁅x r.castSucc, x s.succ⁆ fun t => x (r.castSucc.succAbove (s.succAbove t))
private lemma aZ {ι : Type*} [LinearOrder ι] {p : ℕ} {S : Finset ι}
  (hp : S.card = p) {f : Fin p → ι} (hf : StrictMono f) (hS : Finset.univ.image f = S) :
  ⇑(S.orderEmbOfFin hp) = f :=
  (Finset.orderEmbOfFin_unique hp (fun i => hS ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    hf).symm
private lemma fd {n k : ℕ} (a : k + 1 < n) {u v : Fin n} (h : u < v)
  (b : ¬ (u = ⟨k, Nat.lt_of_succ_lt a⟩ ∧ v = ⟨k + 1, a⟩)) :
  Equiv.swap ⟨k, Nat.lt_of_succ_lt a⟩ ⟨k + 1, a⟩ u <
    Equiv.swap ⟨k, Nat.lt_of_succ_lt a⟩ ⟨k + 1, a⟩ v := by
  change u.1 < v.1 at h; change (Equiv.swap _ _ u).1 < (Equiv.swap _ _ v).1
  simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
private lemma fY {p : ℕ} {r s : Fin (p + 1)} (hrs : r ≤ s) (t : Fin p) :
  r.castSucc.succAbove (s.succAbove t) ≠ s.succ := fun h =>
  Fin.succAbove_ne s t <| Fin.succAbove_right_injective <|
    h.trans (Fin.succAbove_of_le_castSucc r.castSucc s (Fin.castSucc_le_castSucc_iff.mpr hrs)).symm
lemma fj {K : Type u} [Field K] {M : Type v} [AddCommGroup M] [Module K M] {m : ℕ}
    (F : MultilinearMap K (fun _ : Fin m => M) K)
    (q : ∀ (x : Fin m → M) (k : ℕ) (s : k + 1 < m),
      x ⟨k, Nat.lt_of_succ_lt s⟩ = x ⟨k + 1, s⟩ → F x = 0)
    (x : Fin m → M) (i j : Fin m) (hx : x i = x j) (r : i ≠ j) : F x = 0 := by
  suffices H : ∀ (b a : ℕ) (y : Fin m → M) (hb : b < m) (h : a < b),
      y ⟨a, h.trans hb⟩ = y ⟨b, hb⟩ → F y = 0 from
    (LG r).elim (H j.1 i.1 x j.2 · hx) (H i.1 j.1 x i.2 · hx.symm)
  intro b; induction b with
  | zero => simp
  | succ b ih =>
    open Function Equiv in
    intro a y hb d f; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp d) with rfl | ha
    · exact q y a hb f
    · let u : Fin m := ⟨b, Nat.lt_of_succ_lt hb⟩; let w : Fin m := ⟨b + 1, hb⟩
      have c : u ≠ w := Fin.ne_of_val_ne b.lt_succ_self.ne
      have e := q (update (update y u (y u + y w)) w (y u + y w)) b hb (by simp [u, w])
      rw [F.map_update_add, update_comm c, update_comm c, F.map_update_add, F.map_update_add,
        q _ b hb (by simp [u, w]), zero_add, add_eq_left.mpr (q _ b hb (by simp [u, w])),
        update_eq_self, update_eq_self, ← comp_swap_eq_update, ih a _ (Nat.lt_of_succ_lt hb) ha ?_,
        zero_add] at e
      · exact e
      · have g : (⟨a, ha.trans (Nat.lt_of_succ_lt hb)⟩ : Fin m) ≠ u := Fin.ne_of_val_ne ha.ne
        have p : (⟨a, ha.trans (Nat.lt_of_succ_lt hb)⟩ : Fin m) ≠ w := Fin.ne_of_val_ne d.ne
        simpa [u, w, swap_apply_of_ne_of_ne g p] using f
section CeWedge
open Finset Function Equiv
variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
variable (K) in
def ceRaw {p : ℕ} (f : Cochain K L (p + 1)) (x : Fin (p + 2) → L) : K :=
  ∑ r : Fin (p + 1), ∑ s ∈ Ici r, (-1 : K) ^ (r.1 + s.1 + 1) * f (ceArg r s x)
private lemma fZ {p : ℕ} {r s : Fin (p + 1)} (hrs : r ≤ s) (x : Fin (p + 2) → L) (i : Fin (p + 2)) :
  (∀ w, ceArg r s (update x i w) = update (ceArg r s x) 0 ⁅w, x s.succ⁆) ∨
  (∀ w, ceArg r s (update x i w) = update (ceArg r s x) 0 ⁅x r.castSucc, w⁆) ∨
  ∃ t : Fin p, ∀ w, ceArg r s (update x i w) = update (ceArg r s x) t.succ w := by
  have a : r.castSucc ≠ s.succ := (Fin.castSucc_lt_succ_iff.mpr hrs).ne
  rcases eq_or_ne i r.castSucc with rfl | hr
  · exact inl fun _ => funext <| Fin.cases (by simp [ceArg, a.symm]) (by simp [ceArg])
  · rcases eq_or_ne i s.succ with rfl | hs
    · exact inr <| inl fun _ => funext <| Fin.cases (by simp [ceArg, a])
        fun t => by simp [ceArg, fY hrs t]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq fun e : j = s => hs
        (e ▸ Fin.succAbove_of_le_castSucc r.castSucc s (Fin.castSucc_le_castSucc_iff.mpr hrs))
      exact inr <| inr ⟨t, fun _ => funext <| Fin.cases
        (by simp [ceArg, Ne.symm hs, (Fin.succ_ne_zero t).symm])
        fun _ => by simp [ceArg, update_apply]⟩
lemma gd {p : ℕ} (f : Cochain K L (p + 1)) (x : Fin (p + 2) → L) (i : Fin (p + 2)) :
    (∀ y z, ceRaw K f (update x i (y + z)) = ceRaw K f (update x i y) + ceRaw K f (update x i z)) ∧
    ∀ (c : K) y, ceRaw K f (update x i (c • y)) = c • ceRaw K f (update x i y) :=
  ⟨fun _ _ => by
    simp only [ceRaw, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ m => ?_
    rw [← mul_add]; rcases fZ (mem_Ici.mp m) x i with h | h | ⟨_, h⟩ <;>
      simp only [h, add_lie, lie_add, f.map_update_add],
   fun _ _ => by
    simp only [ceRaw, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ m => ?_
    rw [mul_left_comm]; rcases fZ (mem_Ici.mp m) x i with h | h | ⟨_, h⟩ <;>
      simp only [h, smul_lie, lie_smul, f.map_update_smul, smul_eq_mul]⟩
lemma gU {p : ℕ} (f : Cochain K L (p + 1)) (x : Fin (p + 2) → L) (m : ℕ)
    (hm : m + 1 < p + 2) (hx : x ⟨m, Nat.lt_of_succ_lt hm⟩ = x ⟨m + 1, hm⟩) :
    ceRaw K f x = 0 :=
  let a₀ : Fin (p + 2) := ⟨m, by omega⟩; let b₀ : Fin (p + 2) := ⟨m + 1, hm⟩
  let w (q : Fin (p + 1) × Fin (p + 1)) : K := (-1) ^ (q.1.1 + q.2.1 + 1) * f (ceArg q.1 q.2 x)
  have y {n} (i : Fin (n + 1)) (j : Fin n) :
      (i.succAbove j).1 = if j.1 < i.1 then j.1 else j.1 + 1 := by
    simp only [Fin.succAbove, Fin.lt_def, val_castSucc]; split_ifs <;> rfl
  have d : ∀ {r₁ r₂ s₁ s₂ : Fin (p + 1)},
      (r₁.1 = m ∧ r₂.1 = m + 1 ∧ s₁ = s₂ ∨ r₁ = r₂ ∧ r₁.1 < m ∧ s₁.1 + 1 = m ∧ s₂.1 = m) →
      w (r₁, s₁) + w (r₂, s₂) = 0 := fun {r₁ r₂ s₁ s₂} h => by
    have ha : ceArg r₁ s₁ x = ceArg r₂ s₂ x := funext <| Fin.cases
      (by dsimp only [ceArg, Fin.cases_zero]; rcases h with ⟨e1, e2, rfl⟩ | ⟨rfl, _, e1, e2⟩
          · rw [show r₁.castSucc = a₀ from FX e1, show r₂.castSucc = b₀ from FX e2, hx]
          · rw [show s₁.succ = a₀ from FX e1, show s₂.succ = b₀ from FX (congrArg (· + 1) e2), hx])
      fun t => by
        by_cases e : r₁.castSucc.succAbove (s₁.succAbove t) = r₂.castSucc.succAbove (s₂.succAbove t)
        · exact congrArg x e
        · have z : r₁.castSucc.succAbove (s₁.succAbove t) = b₀ ∧
              r₂.castSucc.succAbove (s₂.succAbove t) = a₀ := by
            simp only [Fin.ext_iff, y, val_castSucc, a₀, b₀] at e ⊢
            rcases h with ⟨e1, e2, rfl⟩ | ⟨rfl, hm', e1, e2⟩
            · rw [e1, e2] at e ⊢; split_ifs at e ⊢ <;> omega
            · rw [show s₁.1 = m - 1 by omega, e2] at e ⊢
              by_cases ht : t.1 < m - 1
              · rw [if_pos ht, if_pos (by omega : t.1 < m)] at e; exact (e rfl).elim
              · rw [if_neg ht] at e ⊢; split_ifs at e ⊢ <;> omega
          rw [ceArg, ceArg, Fin.cases_succ, Fin.cases_succ, z.1, z.2]; exact hx.symm
    dsimp only [w]; rw [ha, show r₂.1 + s₂.1 + 1 = r₁.1 + s₁.1 + 1 + 1 by
      rcases h with ⟨e1, e2, e3⟩ | ⟨e3, _, e1, e2⟩ <;> cases e3 <;> omega, pow_succ]; ring
  let g (q : Fin (p + 1) × Fin (p + 1)) : Fin (p + 1) × Fin (p + 1) :=
    if h : q.1.1 = m ∧ m < q.2.1 then (⟨m + 1, by omega⟩, q.2)
    else if q.1.1 = m + 1 then (⟨m, by omega⟩, q.2)
    else if q.1.1 < m ∧ q.2.1 + 1 = m then (q.1, ⟨m, by omega⟩)
    else if q.1.1 < m ∧ q.2.1 = m then (q.1, ⟨m - 1, by omega⟩) else q
  have h0 : ∀ {r s}, r ≤ s → g (r, s) = (r, s) → w (r, s) = 0 := fun {r s} hrs hg => by
    have : r.1 ≤ s.1 := hrs; dsimp only [g] at hg; split_ifs at hg
    all_goals (first
      | (have := congrArg (·.1.1) hg; have := congrArg (·.2.1) hg; dsimp at *; omega) | skip)
    rcases eq_or_ne r.1 m with hr | hr
    · exact mul_eq_zero_of_right _ <| f.map_coord_zero 0 <| show ⁅x _, x _⁆ = 0 by
        rw [show r.castSucc = a₀ from FX hr,
          show s.succ = b₀ from FX (by dsimp [b₀]; omega), hx, lie_self]
    · have hr' : ¬r.1 = m + 1 ∧ ¬(r.1 < m ∧ s.1 + 1 = m) ∧ ¬(r.1 < m ∧ s.1 = m) := ⟨by omega,
        by omega, by omega⟩
      have hd (k : ℕ) (hk : k + 1 < p) (ea : ceArg r s x (Fin.succ ⟨k, by omega⟩) = x a₀)
          (eb : ceArg r s x (Fin.succ ⟨k + 1, hk⟩) = x b₀) : w (r, s) = 0 :=
        mul_eq_zero_of_right _ (f.map_eq_zero_of_eq _ (ea.trans (hx.trans eb.symm))
          (Fin.ne_of_val_ne (by dsimp; omega)))
      have ca (t : Fin p) : (r.castSucc.succAbove (s.succAbove t)).1 =
          if (if t.1 < s.1 then t.1 else t.1 + 1) < r.1 then
            if t.1 < s.1 then t.1 else t.1 + 1
          else (if t.1 < s.1 then t.1 else t.1 + 1) + 1 := by simp only [y, val_castSucc]
      have mk {k} (hk : k < p) {c : Fin (p + 2)}
          (h1 : (k < s.1 ∧ k < r.1 ∧ k = c.1) ∨ (k < s.1 ∧ r.1 ≤ k ∧ k + 1 = c.1) ∨
            (s.1 ≤ k ∧ r.1 ≤ k + 1 ∧ k + 2 = c.1)) : ceArg r s x (Fin.succ ⟨k, hk⟩) = x c :=
        congrArg x (FX (by
          rw [ca]; dsimp only; rcases h1 with ⟨u, v, e⟩ | ⟨u, v, e⟩ | ⟨u, v, e⟩
          · rwa [if_pos u, if_pos v]
          · rwa [if_pos u, if_neg (not_lt.mpr v)]
          · rwa [if_neg (not_lt.mpr u), if_neg (not_lt.mpr v)]))
      by_cases c1 : m < r.1
      · exact hd m (by omega) (mk (by omega) (.inl (by dsimp [a₀]; omega)))
          (mk (by omega) (.inl (by dsimp [b₀]; omega)))
      · by_cases c2 : m < s.1
        · exact hd (m - 1) (by omega) (mk (by omega) (.inr (.inl (by dsimp [a₀]; omega))))
            (mk (by omega) (.inr (.inl (by dsimp [b₀]; omega))))
        · exact hd (m - 2) (by omega) (mk (by omega) (.inr (.inr (by dsimp [a₀]; omega))))
            (mk (by omega) (.inr (.inr (by dsimp [b₀]; omega))))
  (by
  rw [ceRaw, show (∑ r, ∑ s ∈ Ici r, w (r, s)) = ∑ rs with rs.1 ≤ rs.2, w rs by
    simp [sum_filter, Fintype.sum_prod_type, ← mem_Ici]]
  refine sum_involution (fun rs _ => g rs) (fun ⟨r, s⟩ h => ?_)
    (fun _ h hn => (hn <| h0 (z1.mp h).2 ·))
    (fun ⟨r, s⟩ h => by have : r.1 ≤ s.1 := (z1.mp h).2; dsimp only [g]
                        split_ifs <;> simp only [mem_filter, MU, true_and, Fin.le_def] <;> omega)
    fun ⟨r, s⟩ h => by
      have : r.1 ≤ s.1 := (z1.mp h).2
      have eq {q} (a) (e1 : g q = a) (e2 : g a = q) : g (g q) = q := (congrArg g e1).trans e2
      by_cases h1 : r.1 = m ∧ m < s.1
      · exact eq _ (dif_pos h1) (by
          dsimp only [g]; rw [dif_neg (by omega), if_pos rfl]; exact PX (FX h1.1.symm) rfl)
      · by_cases h2 : r.1 = m + 1
        · exact eq (⟨m, by omega⟩, s) (by dsimp only [g]; rw [dif_neg h1, if_pos h2])
            ((dif_pos (⟨rfl, by omega⟩ : m = m ∧ m < s.1)).trans (PX (FX h2.symm) rfl))
        · by_cases h3 : r.1 < m ∧ s.1 + 1 = m
          · exact eq (r, ⟨m, by omega⟩) (by dsimp only [g]; rw [dif_neg h1, if_neg h2, if_pos h3])
              (by dsimp only [g]; rw [dif_neg (by omega), if_neg h2, if_neg (by omega),
                if_pos ⟨h3.1, rfl⟩]; exact PX rfl (FX (by dsimp; omega)))
          · by_cases h4 : r.1 < m ∧ s.1 = m
            · exact eq (r, ⟨m - 1, by omega⟩) (by
                dsimp only [g]; rw [dif_neg h1, if_neg h2, if_neg h3, if_pos h4]) (by
                dsimp only [g]; rw [dif_neg (by omega), if_neg h2,
                  if_pos (⟨h4.1, by omega⟩ : r.1 < m ∧ m - 1 + 1 = m)]
                exact PX rfl (FX h4.2.symm))
            · have e : g (r, s) = (r, s) := by
                dsimp only [g]; rw [dif_neg h1, if_neg h2, if_neg h3, if_neg h4]
              exact eq _ e e
  dsimp only [g]; split_ifs with h1 h2 h3 h4
  · exact d (inl ⟨h1.1, rfl, rfl⟩)
  · exact (add_comm ..).trans (d (inl ⟨rfl, h2, rfl⟩))
  · exact d (inr ⟨rfl, h3.1, h3.2, rfl⟩)
  · exact (add_comm ..).trans (d (inr ⟨rfl, h4.1, by dsimp; omega, h4.2⟩))
  · simp [h0 (z1.mp h).2 (by simp [g, h1, h2, h3, h4])])
def ceMultilinear {p : ℕ} (f : Cochain K L (p + 1)) :
    MultilinearMap K (fun _ : Fin (p + 2) => L) K where
  toFun := ceRaw K f
  map_update_add' {inst} x i := Subsingleton.elim inst _ ▸ (gd f x i).1
  map_update_smul' {inst} x i := Subsingleton.elim inst _ ▸ (gd f x i).2
def differential (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] :
    (p : ℕ) → Cochain K L p →ₗ[K] Cochain K L (p + 1)
  | 0 => 0
  | _ + 1 =>
    { toFun f := ⟨ceMultilinear f, fj (ceMultilinear f) (gU f)⟩
      map_add' f g := AlternatingMap.ext fun x => (sum_congr (rfl : univ = _) fun r _ =>
        (sum_congr (rfl : Ici r = _) fun s _ => mul_add _ (f (ceArg r s x)) (g _)).trans
          sum_add_distrib).trans sum_add_distrib
      map_smul' c f := AlternatingMap.ext fun x => (sum_congr (rfl : univ = _) fun r _ =>
        (sum_congr (rfl : Ici r = _) fun s _ => mul_left_comm _ c (f (ceArg r s x))).trans
          (mul_sum (Ici r) _ c).symm).trans (mul_sum univ _ c).symm }
private abbrev yL := @differential
def IsShuffle (p q : ℕ) (σ : Perm (Fin (p + q))) : Prop :=
  StrictMono (fun i : Fin p => σ (castAdd q i)) ∧ StrictMono (fun j : Fin q => σ (natAdd p j))
instance instDecidablePredIsShuffle (p q : ℕ) : DecidablePred (IsShuffle p q) := fun σ =>
  decidable_of_iff ((∀ a b : Fin p, a < b → (σ (castAdd q a)).1 < (σ (castAdd q b)).1) ∧
    ∀ a b : Fin q, a < b → (σ (natAdd p a)).1 < (σ (natAdd p b)).1)
    ⟨fun ⟨u, v⟩ => ⟨fun _ _ h => u _ _ h, fun _ _ h => v _ _ h⟩,
     fun ⟨u, v⟩ => ⟨fun _ _ h => u h, fun _ _ h => v h⟩⟩
def wedgeRaw {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) (x : Fin (p + q) → L) : K :=
  ∑ σ ∈ univ.filter (IsShuffle p q), ((Perm.sign σ : ℤ) : K) *
    (f (fun i => x (σ (castAdd q i))) * g (fun j => x (σ (natAdd p j))))
lemma gq {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) (x : Fin (p + q) → L) (k : ℕ)
    (w : k + 1 < p + q) (hx : x ⟨k, Nat.lt_of_succ_lt w⟩ = x ⟨k + 1, w⟩) :
    wedgeRaw f g x = 0 :=
  let a : Fin (p + q) := ⟨k, Nat.lt_of_succ_lt w⟩; let b : Fin (p + q) := ⟨k + 1, w⟩
  have c : a ≠ b := Fin.ne_of_val_ne k.lt_succ_self.ne
  have hτ : ∀ i, x (swap a b i) = x i := fun i => by
    simp only [swap_apply_def]; split_ifs <;> simp_all [a, b]
  have d : ∀ {σ}, IsShuffle p q σ → ¬ IsShuffle p q (swap a b * σ) →
      f (fun i => x (σ (castAdd q i))) * g (fun j => x (σ (natAdd p j))) = 0 :=
    fun r nh => by
      by_contra hn; obtain ⟨s, t⟩ := mul_ne_zero_iff.mp hn; exact nh
        ⟨fun _ _ h => fd w (r.1 h) fun ⟨e1, e2⟩ =>
          s (f.map_eq_zero_of_eq _ (by simp only [e1, e2]; exact hx) h.ne),
         fun _ _ h => fd w (r.2 h) fun ⟨e1, e2⟩ =>
          t (g.map_eq_zero_of_eq _ (by simp only [e1, e2]; exact hx) h.ne)⟩
  (by
  refine sum_involution (fun σ _ => if IsShuffle p q (swap a b * σ) then swap a b * σ else σ)
    (fun σ hσ => ?_) (fun σ hσ hn e => ?_)
    (fun _ hσ => by split_ifs with h <;> [exact z1.mpr ⟨mem_univ _, h⟩; exact hσ])
    fun σ hσ => by
      by_cases h : IsShuffle p q (swap a b * σ)
      · rw [if_pos h, ← MA, swap_mul_self, M3, if_pos (z1.mp hσ).2]
      · simp only [if_neg h]
  · by_cases h : IsShuffle p q (swap a b * σ)
    · simp only [if_pos h, Perm.mul_apply, hτ, ML, Perm.sign_swap c, Units.val_mul,
        Units.val_neg, val_one, CM, Int.cast_neg, Int.cast_one]; ring
    · simp [if_neg h, d (z1.mp hσ).2 h]
  · split_ifs at e with h
    · exact c (by simpa using (congrArg (· a) (mul_right_cancel (e.trans (M3 σ).symm))).symm)
    · exact hn (by simp [d (z1.mp hσ).2 h]))
private lemma fe {α : Type*} {p q : ℕ} (σ : Perm (Fin (p + q))) (x : Fin (p + q) → α)
  (i : Fin (p + q)) :
  (∃ a, ∀ w, (fun k => update x i w (σ (castAdd q k))) = update (x ∘ σ ∘ castAdd q) a w ∧
    (fun k => update x i w (σ (natAdd p k))) = x ∘ σ ∘ natAdd p) ∨
  ∃ b, ∀ w, (fun k => update x i w (σ (castAdd q k))) = x ∘ σ ∘ castAdd q ∧
    (fun k => update x i w (σ (natAdd p k))) = update (x ∘ σ ∘ natAdd p) b w := by
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ : (∃ a, i = σ (castAdd q a)) ∨ ∃ b, i = σ (natAdd p b) := by
    rw [← σ.apply_symm_apply i]
    exact Fin.addCases (fun a => .inl ⟨a, rfl⟩) (fun b => .inr ⟨b, rfl⟩) (σ.symm i)
  · exact .inl ⟨a, fun _ => ⟨by ext; simp [update_apply], by
      ext; simp [show ∀ k, natAdd p k ≠ castAdd q a from
        fun _ => Fin.ne_of_val_ne (by dsimp; omega)]⟩⟩
  · exact .inr ⟨b, fun _ => ⟨by
      ext; simp [show ∀ k, castAdd q k ≠ natAdd p b from
        fun _ => Fin.ne_of_val_ne (by dsimp; omega)], by ext; simp [update_apply]⟩⟩
lemma eT {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) (x : Fin (p + q) → L) (i : Fin (p + q)) :
    (∀ y z, wedgeRaw f g (update x i (y + z)) =
      wedgeRaw f g (update x i y) + wedgeRaw f g (update x i z)) ∧
    ∀ (c : K) y, wedgeRaw f g (update x i (c • y)) = c • wedgeRaw f g (update x i y) :=
  ⟨fun _ _ => by simp only [wedgeRaw, ← sum_add_distrib]; refine sum_congr rfl fun σ _ => ?_
                 rcases fe σ x i with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [(h _).1, (h _).2] <;> ring,
   fun _ _ => by simp only [wedgeRaw, smul_eq_mul, mul_sum]; refine sum_congr rfl fun σ _ => ?_
                 rcases fe σ x i with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [(h _).1, (h _).2] <;> ring⟩
def wedgeMultilinear {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) :
    MultilinearMap K (fun _ : Fin (p + q) => L) K where
  toFun := wedgeRaw f g
  map_update_add' {inst} x i := Subsingleton.elim inst _ ▸ (eT f g x i).1
  map_update_smul' {inst} x i := Subsingleton.elim inst _ ▸ (eT f g x i).2
def wedgeApp {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) : Cochain K L (p + q) :=
  ⟨wedgeMultilinear f g, fj (wedgeMultilinear f g) (gq f g)⟩
def cochainWedge (p q : ℕ) : Cochain K L p →ₗ[K] Cochain K L q →ₗ[K] Cochain K L (p + q) where
  toFun f := ⟨⟨wedgeApp f, fun _ _ => AlternatingMap.ext fun _ =>
      (sum_congr rfl fun _ _ => (congrArg _ (mul_add ..)).trans (mul_add ..)).trans
        sum_add_distrib⟩,
    fun _ _ => AlternatingMap.ext fun _ =>
      (sum_congr rfl fun _ _ => (congrArg _ (mul_left_comm ..)).trans (mul_left_comm ..)).trans
        (mul_sum ..).symm⟩
  map_add' _ _ := LinearMap.ext fun _ => AlternatingMap.ext fun _ =>
    (sum_congr rfl fun _ _ => (congrArg _ (add_mul ..)).trans (mul_add ..)).trans sum_add_distrib
  map_smul' _ _ := LinearMap.ext fun _ => AlternatingMap.ext fun _ =>
    (sum_congr rfl fun _ _ => (congrArg _ (mul_assoc ..)).trans (mul_left_comm ..)).trans
      (mul_sum ..).symm
private abbrev zM := @cochainWedge
variable (K L) in
def cochainOne : Cochain K L 0 := AlternatingMap.constOfIsEmpty K L (Fin 0) (1 : K)
end CeWedge
section ShuffleSign
open Finset
variable {ι : Type*} [LinearOrder ι]
def shuffleInv (A B : Finset ι) : ℕ := #{ab ∈ A ×ˢ B | ab.2 < ab.1}
def shuffleSign (A B : Finset ι) : ℤ := (-1 : ℤ) ^ shuffleInv A B
private lemma dx (a : ι) {b : ι} {T : Finset ι} (hb : b ∉ T) :
  shuffleSign {a} (insert b T) = (if b < a then -1 else 1) * shuffleSign {a} T := by
  have c (S : Finset ι) : shuffleInv {a} S = #{x ∈ S | x < a} := by
    simp [shuffleInv, singleton_product, filter_map]
  simp only [shuffleSign, c, filter_insert]; split_ifs <;> simp [hb, pow_succ, mul_comm]
private lemma au (A B : Finset ι) : shuffleSign A B * shuffleSign A B = 1 := by
  simp only [shuffleSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma gA {A B C : Finset ι} (a : Disjoint A B) (b : Disjoint B C) :
  shuffleSign A B * shuffleSign (A ∪ B) C = shuffleSign A (B ∪ C) * shuffleSign B C := by
  simp only [shuffleSign, ← pow_add, shuffleInv, card_filter, sum_product, sum_union a,
    sum_union b, SA, add_assoc]
private lemma cT {A B : Finset ι} (f : Disjoint A B) :
  shuffleSign A B = (-1 : ℤ) ^ (A.card * B.card) * shuffleSign B A := by
  have h : shuffleInv A B + shuffleInv B A = #A * #B := by
    simp only [shuffleInv, card_filter, sum_product]
    rw [sum_comm (s := B), ← SA, ← card_product, card_eq_sum_ones, sum_product]
    refine sum_congr rfl fun a c => ?_; rw [← SA]; refine sum_congr rfl fun b d => ?_
    rcases LG (fun e : a = b => DL.mp f c (e ▸ d)) with h | h <;> simp [h, h.not_gt]
  rw [← h, pow_add, MA, ← shuffleSign, ← shuffleSign, au, M2]
end ShuffleSign
abbrev SetPartitionSpace (K : Type u) (W : Type*) := W → K
private abbrev yH := @SetPartitionSpace
def spBasis (K : Type u) [Field K] {W : Type*} [DecidableEq W] (w : W) :
    SetPartitionSpace K W := fun w' => if w' = w then 1 else 0
private abbrev zS := @spBasis
section SpMul
open Finset
variable {K : Type u} [Field K] {W ι : Type*} [Fintype W] [LinearOrder ι]
variable (K) in
noncomputable def spMulRaw (Φ : W → Finset ι) (a b : SetPartitionSpace K W) (w : W) : K :=
  ∑ u, ∑ v, if Disjoint (Φ u) (Φ v) ∧ Φ u ∪ Φ v = Φ w then
    a u * b v * (shuffleSign (Φ u) (Φ v) : K) else 0
lemma e8 (Φ : W → Finset ι) :
    (∀ a b c, spMulRaw K Φ a (b + c) = spMulRaw K Φ a b + spMulRaw K Φ a c) ∧
    (∀ a (r : K) b, spMulRaw K Φ a (r • b) = r • spMulRaw K Φ a b) ∧
    (∀ a b c, spMulRaw K Φ (a + b) c = spMulRaw K Φ a c + spMulRaw K Φ b c) ∧
    ∀ (r : K) a b, spMulRaw K Φ (r • a) b = r • spMulRaw K Φ a b :=
  ⟨fun _ _ _ => funext fun _ => by simp [spMulRaw, ← sum_add_distrib, ← ite_add_zero, mul_add,
      add_mul],
   fun _ _ _ => funext fun _ => by simp [spMulRaw, mul_sum, mul_ite, mul_left_comm, mul_assoc],
   fun _ _ _ => funext fun _ => by simp [spMulRaw, ← sum_add_distrib, ← ite_add_zero, add_mul],
   fun _ _ _ => funext fun _ => by simp [spMulRaw, mul_sum, mul_ite, mul_assoc]⟩
variable (K) in
noncomputable def spMul (Φ : W → Finset ι) :
    SetPartitionSpace K W →ₗ[K] SetPartitionSpace K W →ₗ[K] SetPartitionSpace K W where
  toFun a := ⟨⟨spMulRaw K Φ a, (e8 Φ).1 a⟩, (e8 Φ).2.1 a⟩
  map_add' a b := LinearMap.ext ((e8 Φ).2.2.1 a b)
  map_smul' r a := LinearMap.ext ((e8 Φ).2.2.2 r a)
private lemma cW [DecidableEq W] (Φ : W → Finset ι) (u v w : W) :
  spMul K Φ (spBasis K u) (spBasis K v) w =
    if Disjoint (Φ u) (Φ v) ∧ Φ u ∪ Φ v = Φ w then (shuffleSign (Φ u) (Φ v) : K) else 0 := by
  simp only [spMul, spMulRaw, LinearMap.coe_mk, AddHom.coe_mk, spBasis]
  rw [sum_eq_single_of_mem u (MU u) fun _ _ h => SZ fun _ _ => by simp [h],
    sum_eq_single_of_mem v (MU v) fun _ _ h => by simp [h]]; simp
private lemma aN [DecidableEq W] {Φ : W → Finset ι} (hΦ : Injective Φ)
  (u v w : W) (hd : Disjoint (Φ u) (Φ v)) (hun : Φ u ∪ Φ v = Φ w) :
  spMul K Φ (spBasis K u) (spBasis K v) = (shuffleSign (Φ u) (Φ v) : K) • spBasis K w :=
  funext fun w' => by
    rw [cW]; by_cases h : w' = w
    · simp [spBasis, h, hd, hun]
    · simp [spBasis, h, show Φ u ∪ Φ v ≠ Φ w' from fun e => h (hΦ (e.symm.trans hun))]
private lemma b8 [DecidableEq W] {Φ : W → Finset ι} (_ : Injective Φ)
  (u v : W) (h : ¬ (Disjoint (Φ u) (Φ v) ∧ ∃ w, Φ u ∪ Φ v = Φ w)) :
  spMul K Φ (spBasis K u) (spBasis K v) = 0 :=
  funext fun w => (cW Φ u v w).trans (if_neg fun ⟨hd, hw⟩ => h ⟨hd, w, hw⟩)
private lemma b5 {K : Type u} [Field K] {W : Type*} [Fintype W] [DecidableEq W]
  (a : SetPartitionSpace K W) : a = ∑ w : W, a w • spBasis K w := by ext; simp [spBasis]
lemma d4 {Φ : W → Finset ι} (hΦ : Injective Φ)
    (g : ∀ u v z, Disjoint (Φ u) (Φ v) → Disjoint (Φ v) (Φ z) → Disjoint (Φ u) (Φ z) →
      ∀ w, Φ u ∪ Φ v ∪ Φ z = Φ w → ((∃ uv, Φ u ∪ Φ v = Φ uv) ↔ (∃ vz, Φ v ∪ Φ z = Φ vz)))
    (a b c : SetPartitionSpace K W) :
    spMul K Φ (spMul K Φ a b) c = spMul K Φ a (spMul K Φ b c) := by
  classical
  rw [b5 a, b5 b, b5 c]; simp only [map_sum, MS, LU, LS]
  refine sum_congr rfl fun z _ => congrArg _ <| sum_congr rfl fun v _ => congrArg _ <|
    sum_congr rfl fun u _ => congrArg _ <| funext fun w => ?_
  by_cases h : Disjoint (Φ u) (Φ v) ∧ Disjoint (Φ v) (Φ z) ∧ Disjoint (Φ u) (Φ z) ∧
      Φ u ∪ Φ v ∪ Φ z = Φ w
  · obtain ⟨d1, d2, d3, d⟩ := h; have f := g u v z d1 d2 d3 w d
    by_cases e : ∃ x, Φ u ∪ Φ v = Φ x
    · obtain ⟨uv, eu⟩ := e; obtain ⟨vz, ev⟩ := f.mp ⟨uv, eu⟩
      simp [aN hΦ _ _ _ d1 eu, aN hΦ _ _ _ d2 ev, cW, d1, d2, d3, ← eu, ← ev, ← union_assoc, d,
        ← Int.cast_mul, mul_comm (shuffleSign (Φ v) _), gA d1 d2]
    · simp [b8 hΦ _ _ (e ·.2), b8 hΦ _ _ (mt f.mpr e ·.2)]
  · rw [show spMul K Φ (spMul K Φ _ _) _ w = 0 by
      by_cases e : Disjoint (Φ u) (Φ v) ∧ ∃ x, Φ u ∪ Φ v = Φ x
      · obtain ⟨d1, _, eu⟩ := e; simp only [aN hΦ _ _ _ d1 eu, MS, LS, Pi.smul_apply,
          smul_eq_mul, cW, ← eu, mul_eq_zero, ite_eq_right_iff]
        exact .inr fun ⟨d3, d⟩ => (h ⟨d1, (disjoint_union_left.mp d3).2,
          (disjoint_union_left.mp d3).1, d⟩).elim
      · simp [b8 hΦ _ _ e]]; symm
    by_cases e : Disjoint (Φ v) (Φ z) ∧ ∃ x, Φ v ∪ Φ z = Φ x
    · obtain ⟨d2, _, ev⟩ := e
      simp only [aN hΦ _ _ _ d2 ev, MS, Pi.smul_apply, smul_eq_mul, cW,
        ← ev, mul_eq_zero, ite_eq_right_iff]
      exact .inr fun ⟨d1, d⟩ => (h ⟨(disjoint_union_right.mp d1).1, d2,
        (disjoint_union_right.mp d1).2, (union_assoc ..).trans d⟩).elim
    · simp [b8 hΦ _ _ e]
end SpMul
private abbrev a8 (K : Type u) [Field K] (ι : Type*) [Fintype ι] : Type _ := Finset ι → K
section
variable (K : Type u) [Field K] {ι : Type*} [Fintype ι]
private def O [DecidableEq ι] (S : Finset ι) : a8 K ι := (if · = S then 1 else 0)
private def a5 [LinearOrder ι] (a : ι) : a8 K ι →ₗ[K] a8 K ι where
  toFun v := ∑ S, if a ∈ S then 0 else (v S * (shuffleSign {a} S : K)) • O K (insert a S)
  map_add' _ _ := by
    rw [← SA]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp [add_mul, add_smul]
  map_smul' _ _ := by simp [mul_assoc, ← smul_smul, smul_ite, Finset.smul_sum]
private def a3 [LinearOrder ι] (a : ι) : a8 K ι →ₗ[K] a8 K ι where
  toFun v := ∑ S, if a ∈ S then (v S * (shuffleSign {a} (S.erase a) : K)) • O K (S.erase a) else 0
  map_add' _ _ := by simp [add_mul, add_smul, ← sum_add_distrib, ← ite_add_zero]
  map_smul' _ _ := by simp [mul_assoc, ← smul_smul, smul_ite, Finset.smul_sum]
private def aw (p : ℕ) : a8 K ι →ₗ[K] a8 K ι where
  toFun v S := if S.card = p then v S else 0
  map_add' _ _ := funext fun _ => by dsimp; split_ifs <;> [rfl; exact (A0 0).symm]
  map_smul' c _ := funext fun _ => by dsimp; split_ifs <;> [rfl; exact (M0 c).symm]
variable {K}
private lemma dD [DecidableEq ι] (v : a8 K ι) : v = ∑ S : Finset ι, v S • O K S := b5 v
private lemma bz [DecidableEq ι] {F G : a8 K ι →ₗ[K] a8 K ι}
  (h : ∀ S, F (O K S) = G (O K S)) (v : a8 K ι) : F v = G v := by
  rw [dD v]; simp [h]
private lemma e5 {p : ℕ} {v : a8 K ι} (hv : aw K p v = v) {S : Finset ι}
  (a : S.card ≠ p) : v S = 0 := by simpa [aw, a] using (CF hv S).symm
private lemma bN {M : Type*} [DecidableEq ι] [yD M] [Module K M] {p : ℕ}
  {F G : a8 K ι →ₗ[K] M} (h : ∀ S, S.card = p → F (O K S) = G (O K S))
  {v : a8 K ι} (hv : aw K p v = v) : F v = G v := by
  rw [dD v]; simp only [map_sum, MS]; refine sum_congr rfl fun S _ => ?_
  by_cases a : S.card = p
  · rw [h S a]
  · simp [e5 hv a]
end
section
variable {K : Type u} [Field K] {L : Type v} {ι : Type*}
private noncomputable def bP [LieRing L] [LieAlgebra K L] (B : Basis ι K L)
    (a b c : ι) : K := B.repr ⁅B a, B b⁆ c
private noncomputable def ap [LieRing L] [LieAlgebra K L] [Fintype ι] [LinearOrder ι]
    (B : Basis ι K L) : a8 K ι →ₗ[K] a8 K ι :=
  -∑ a : ι, ∑ b ∈ Finset.univ.filter (a < ·), ∑ c : ι,
    bP B a b c • ((a5 K a).comp ((a5 K b).comp (a3 K c)))
private noncomputable def bF [yD L] [Module K L] [LinearOrder ι]
    (B : Basis ι K L) (S : Finset ι) (p : ℕ) (hp : S.card = p) :
    AlternatingMap K L K (Fin p) :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun s => B.coord (S.orderEmbOfFin hp s))
private noncomputable def aj [yD L] [Module K L] [Fintype ι] [LinearOrder ι]
    (B : Basis ι K L) (p : ℕ) : a8 K ι →ₗ[K] AlternatingMap K L K (Fin p) where
  toFun v := ∑ S : {S : Finset ι // S.card = p}, v S.1 • bF B S.1 p S.2
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_smul, Finset.smul_sum]
end
section ExtCalc
open Finset
private lemma ft {ι : Type*} [LinearOrder ι] {p q : ℕ} {S T U : Finset ι}
  (hp : #S = p) (hq : #T = q) (hU : #U = p + q) (jd : Disjoint S T) (jc : S ∪ T = U) :
  ∃ σ : Perm (Fin (p + q)), IsShuffle p q σ ∧
    (∀ i, U.orderEmbOfFin hU (σ (castAdd q i)) = S.orderEmbOfFin hp i) ∧
    (∀ j, U.orderEmbOfFin hU (σ (natAdd p j)) = T.orderEmbOfFin hq j) ∧
    (σ.sign : ℤ) = shuffleSign S T :=
  let s := S.orderEmbOfFin hp; let t := T.orderEmbOfFin hq; let f := U.orderIsoOfFin hU
  have c : ∀ i j, s i ≠ t j := fun i j e =>
    DL.mp jd (orderEmbOfFin_mem S hp i) (e ▸ orderEmbOfFin_mem T hq j)
  have r i : s i ∈ U := jc ▸ zH T (orderEmbOfFin_mem S hp i)
  have w j : t j ∈ U := jc ▸ zE S (orderEmbOfFin_mem T hq j)
  let σ : Perm (Fin (p + q)) := ofBijective
    (Fin.addCases (fun i => f.symm ⟨s i, r i⟩) fun j => f.symm ⟨t j, w j⟩) <|
    Finite.injective_iff_bijective.mp fun a b h => by
      induction a using Fin.addCases <;> induction b using Fin.addCases <;>
        simp only [Fin.addCases_left, Fin.addCases_right, EmbeddingLike.apply_eq_iff_eq,
          Subtype.mk.injEq, s, t] at h
      exacts [congrArg _ h, (c _ _ h).elim, (c _ _ h.symm).elim, congrArg _ h]
  have g i : U.orderEmbOfFin hU (σ (castAdd q i)) = s i := by
    simp only [σ, Equiv.ofBijective_apply, Fin.addCases_left]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨s i, r i⟩)
  have k j : U.orderEmbOfFin hU (σ (natAdd p j)) = t j := by
    simp only [σ, Equiv.ofBijective_apply, Fin.addCases_right]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨t j, w j⟩)
  have d : IsShuffle p q σ := ⟨fun _ _ h => (U.orderEmbOfFin hU).lt_iff_lt.mp (by simp [g, s, h]),
     fun _ _ h => (U.orderEmbOfFin hU).lt_iff_lt.mp (by simp [k, t, h])⟩
  (by
  refine ⟨σ, d, g, k, ?_⟩
  rw [σ.sign_eq_prod_prod_Iio, Fin.prod_univ_add, prod_eq_one fun i _ => prod_eq_one fun y z =>
      if_pos <| by have x : y.1 < i.1 := zJ.mp (mem_Iio.mp z)
                   exact (FX rfl : castAdd q ⟨y.1, x.trans i.2⟩ = y) ▸ d.1 x,
    M3, prod_congr rfl fun j _ => show _ = ∏ i, if t j < s i then (-1 : ℤˣ) else 1 by
      rw [show Iio _ = univ.filter (· < natAdd p j) by ext; simp, prod_filter,
        Fin.prod_univ_add, prod_eq_one fun (j' : Fin q) _ => by
          split_ifs with h1 h2; exacts [rfl, (h2 (d.2 (zJ.mpr
            (by change p + j'.1 < p + j.1 at h1; omega)))).elim, rfl], M2]
      exact prod_congr rfl fun i _ => by
        rw [if_pos (Fin.lt_def.mpr (by dsimp; omega))]
        simp only [← (U.orderEmbOfFin hU).lt_iff_lt, g, k]
        rcases LG (c i j) with h | h <;> simp [h, h.not_gt], prod_comm]
  simp only [prod_ite, prod_const_one, M2, prod_const, prod_pow_eq_pow_sum,
    Units.val_pow_eq_pow_val, Units.val_neg, val_one, shuffleSign, shuffleInv, card_filter,
    sum_product]
  conv_rhs => rw [← S.map_orderEmbOfFin_univ hp, sum_map]
  refine congrArg _ (sum_congr rfl fun _ _ => ?_)
  conv_rhs => rw [← T.map_orderEmbOfFin_univ hq, sum_map]
  rfl)
section
variable {K : Type u} [Field K] {L : Type v} [AddCommGroup L] [Module K L] {ι : Type*}
  [LinearOrder ι] (B : Basis ι K L)
private lemma cX [Fintype ι] {m n : ℕ} (h : m = n) (v : a8 K ι) :
  (aj B m v).domDomCongr (finCongr h) = aj B n v := by subst h; rfl
private lemma gg {p : ℕ} {φ ψ : AlternatingMap K L K (Fin p)}
  (h : ∀ (S : Finset ι) (c : #S = p), φ (B ∘ S.orderEmbOfFin c) = ψ (B ∘ S.orderEmbOfFin c)) :
  φ = ψ := Basis.ext_alternating B fun g hg => by
  let S := univ.image g; have c : #S = p := by rw [CI _ hg, card_fin]
  let e : Fin p ≃ S := ofBijective (fun i => ⟨g i, z7 g (MU i)⟩)
    ⟨fun _ _ e => hg (Subtype.ext_iff.mp e), fun ⟨_, a⟩ => let ⟨i, _, b⟩ := z3.mp a; ⟨i, SX b⟩⟩
  rw [show (fun i => B (g i)) = (B ∘ S.orderEmbOfFin c) ∘ e.trans (S.orderIsoOfFin c).symm from
    funext fun i => congrArg (B ·.1) ((S.orderIsoOfFin c).apply_symm_apply (e i)).symm,
    φ.map_perm, ψ.map_perm, h S c]
private lemma cG (S : Finset ι) {p : ℕ} (g : #S = p) {f : Fin p → ι} (hf : StrictMono f) :
  bF B S p g (B ∘ f) = if S = univ.image f then 1 else 0 := by
  classical
  change Matrix.det (fun r s => B.repr (B (f r)) (S.orderEmbOfFin g s)) = _; split_ifs with hS
  · rw [aZ g hf hS.symm, ← Matrix.det_one (n := Fin p)]
    exact congrArg _ (Matrix.ext fun _ _ => by
      simp [Finsupp.single_apply, Matrix.one_apply, hf.injective.eq_iff])
  · obtain ⟨a, c, d⟩ := not_subset.mp fun b => hS <| eq_of_subset_of_card_le b
      (by rw [g, CI _ hf.injective, card_fin])
    obtain ⟨s₀, b₀⟩ : a ∈ Set.range (S.orderEmbOfFin g) := by rwa [RO]
    exact Matrix.det_eq_zero_of_column_eq_zero s₀ fun r => by simp [Basis.repr_self,
      show f r ≠ S.orderEmbOfFin g s₀ from fun e => d (b₀ ▸ e ▸ z7 f (mem_univ r))]
end
variable {K : Type u} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
private lemma aB (a : ι) (S : Finset ι) : a5 K a (O K S) =
  if a ∈ S then 0 else (shuffleSign {a} S : K) • O K (insert a S) :=
  (sum_eq_single_of_mem S (MU S) fun _ _ h => by split_ifs <;> simp [O, h]).trans
    (by split_ifs <;> simp [O])
private lemma ag (a : ι) (S : Finset ι) : a3 K a (O K S) =
  if a ∈ S then (shuffleSign {a} (S.erase a) : K) • O K (S.erase a) else 0 :=
  (sum_eq_single_of_mem S (MU S) fun _ _ h => by split_ifs <;> simp [O, h]).trans
    (by split_ifs <;> simp [O])
private lemma cv (a b : ι) (v : a8 K ι) :
  a5 K a (a3 K b v) + a3 K b (a5 K a v) = if a = b then v else 0 := by
  by_cases c : a = b
  · subst c; rw [if_pos rfl]
    exact bz (F := a5 K a ∘ₗ a3 K a + a3 K a ∘ₗ a5 K a) (G := .id)
      (fun S => by by_cases h : a ∈ S <;> simp [ag, aB, h, insert_erase,
        smul_smul, ← Int.cast_mul, au]) v
  · rw [if_neg c]; refine bz (F := a5 K a ∘ₗ a3 K b + a3 K b ∘ₗ a5 K a)
      (G := 0) (fun S => ?_) v; dsimp
    by_cases h : a ∉ S ∧ b ∈ S
    · obtain ⟨ha, hb⟩ := h; let T := S.erase b; have d : a ∉ T := (ha <| mem_of_mem_erase ·)
      simp only [ag, aB, ha, hb, ↓reduceIte, MS, T, d,
        mem_insert_of_mem hb, SM, erase_insert_of_ne c, ← add_smul, ← CM,
        ← Int.cast_add, show shuffleSign {b} T * shuffleSign {a} T +
          shuffleSign {a} S * shuffleSign {b} (insert a T) = 0 by
            rw [← IE hb, dx a (notMem_erase b S), dx b d]
            rcases LG c with l | l <;> simp [l, l.not_gt] <;> ring,
        Int.cast_zero, zero_smul]
    · by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp_all [ag, aB, Ne.symm c]
private lemma bf (a b : ι) (v : a8 K ι) : a5 K a (a5 K b v) = -a5 K b (a5 K a v) :=
  bz (F := a5 K a ∘ₗ a5 K b) (G := -(a5 K b ∘ₗ a5 K a)) (fun S => by
    by_cases h : a ≠ b ∧ a ∉ S ∧ b ∉ S
    · obtain ⟨hab, ha, hb⟩ := h; dsimp
      simp only [aB, ha, hb, mem_insert, hab, hab.symm, or_self, ↓reduceIte, MS,
        SM, insert_comm a b S, ← neg_smul, ← CM, dx a hb, dx b ha]
      exact congrArg (· • _) (by rcases LG hab with l | l <;> simp [l, l.not_gt, mul_comm])
    · by_cases hab : a = b <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp_all [aB]) v
private lemma ff (a : ι) (v : a8 K ι) : a5 K a (a5 K a v) = 0 :=
  bz (F := a5 K a ∘ₗ a5 K a) (G := 0)
    (fun S => by by_cases h : a ∈ S <;> simp [aB, h]) v
private lemma aP (a b : ι) (v : a8 K ι) : a3 K a (a3 K b v) = -a3 K b (a3 K a v) :=
  bz (F := a3 K a ∘ₗ a3 K b) (G := -(a3 K b ∘ₗ a3 K a)) (fun S => by
    by_cases h : a ≠ b ∧ a ∈ S ∧ b ∈ S
    · obtain ⟨hab, ha, hb⟩ := h; dsimp; have ha' : a ∈ S.erase b := mem_erase.mpr ⟨hab, ha⟩
      have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
      simp only [ag, ha, hb, ha', hb', ↓reduceIte, MS, SM,
        erase_right_comm (s := S) (a := a), ← neg_smul, ← CM]
      conv_lhs => arg 1; arg 1; arg 1; rw [← IE ha']
      conv_rhs => arg 1; arg 1; arg 1; arg 1; rw [← IE hb', erase_right_comm]
      rw [dx b (notMem_erase a _), dx a (notMem_erase b S <| mem_of_mem_erase ·)]
      exact congrArg (· • _) (by
        rcases LG hab with l | l <;> simp [l, l.not_gt] <;> ring)
    · by_cases hab : a = b <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp_all [ag]) v
private lemma du (a : ι) (S : Finset ι) :
  a5 K a (a3 K a (O K S)) = (if a ∈ S then (1 : K) else 0) • O K S := by
  by_cases b : a ∈ S <;> simp [ag, aB, b, insert_erase, smul_smul, ← Int.cast_mul, au]
private lemma c9 {a b : ι} (e : a ≠ b) (S : Finset ι) : a5 K a (a5 K b (a3 K b (a3 K a (O K S)))) =
    (if a ∈ S ∧ b ∈ S then (1 : K) else 0) • O K S := by
  by_cases c : a ∈ S
  · rw [ag, if_pos c, MS, MS, MS, du]
    by_cases d : b ∈ S <;> simp [c, d, e.symm, aB, insert_erase, smul_smul, ← Int.cast_mul, au]
  · simp [ag, c]
private lemma bW {p : ℕ} {S : Finset ι} (hp : #S = p) : aw K p (O K S) = O K S :=
  funext fun T => by dsimp [aw, O]; split_ifs <;> first | rfl | (subst_vars; contradiction)
private lemma bM (S T : Finset ι) : spMul K id (O K S) (O K T) =
  if Disjoint S T then (shuffleSign S T : K) • O K (S ∪ T) else 0 := by
  split_ifs with h
  · exact aN Function.injective_id S T (S ∪ T) h rfl
  · exact b8 Function.injective_id S T (h ·.1)
private lemma gh (a : ι) (z : a8 K ι) : a5 K a z = spMul K id (O K {a}) z :=
  bz (G := spMul K id _) (fun T => by by_cases h : a ∈ T <;> simp [aB, bM, h]) z
private lemma eD (a : ι) (x y : a8 K ι) : a5 K a (spMul K id x y) = spMul K id (a5 K a x) y := by
  rw [gh, gh, d4 Function.injective_id (by simp)]
private lemma gX (g : ι) (S : Finset ι) (w : a8 K ι) :
  a3 K g (spMul K id (O K S) w) = spMul K id (a3 K g (O K S)) w +
    ((-1 : K) ^ #S) • spMul K id (O K S) (a3 K g w) := by
  induction S using Finset.induction_on with
  | empty => simp [ag, bz (F := spMul K id (O K ∅)) (G := .id)
      fun (_ : Finset ι) => by simp [bM, shuffleSign, shuffleInv]]
  | insert a S ha ih =>
    have b := fun z : a8 K ι => eq_sub_of_add_eq' (cv a g z)
    rw [show O K (insert a S) = (shuffleSign {a} S : K) • a5 K a (O K S) by
        simp [aB, ha, SM, ← CM, au],
      CN ha, pow_succ, mul_neg, M2, LinearMap.map_smul₂, MS, MS,
      LinearMap.map_smul₂, LinearMap.map_smul₂, smul_comm (-((-1 : K) ^ #S)), ← smul_add,
      ← eD, b, ih, MD, MS, eD, eD, b, map_sub,
      LinearMap.sub_apply, neg_smul, apply_ite (spMul K id · w), MZ, LinearMap.zero_apply]
    exact congrArg _ (by abel)
private lemma eE {p q : ℕ} {u w : a8 K ι} (hu : aw K p u = u)
  (hw : aw K q w = w) : aw K (p + q) (spMul K id u w) = spMul K id u w := by
  let F := aw K (p + q) ∘ₗ (spMul K id).flip w; let G := (spMul K id).flip w
  refine (bN (F := F) (G := G) (fun S hS => ?_) hu : F u = G u)
  let F' := aw K (p + q) ∘ₗ spMul K id (O K S); let G' := spMul K id (O K S)
  exact (bN (F := F') (G := G') (fun _ hT => by
    dsimp [F', G']; rw [bM]; split_ifs with d <;> simp [d, bW, hS, hT]) hw : F' w = G' w)
variable {L : Type v} [LieRing L] [LieAlgebra K L] (B : Basis ι K L)
private noncomputable def dt (p : ℕ) : Cochain K L p →ₗ[K] a8 K ι where
  toFun φ S := if h : #S = p then φ (B ∘ S.orderEmbOfFin h) else 0
  map_add' _ _ := funext fun _ => by dsimp; split_ifs <;> [rfl; exact (A0 0).symm]
  map_smul' c _ := funext fun _ => by dsimp; split_ifs <;> [rfl; exact (M0 c).symm]
private lemma bU (p : ℕ) (S : Finset ι) :
  aj B p (O K S) = if h : #S = p then bF B S p h else 0 := by
  simp only [aj, LinearMap.coe_mk, AddHom.coe_mk, O]; split_ifs with h
  · rw [sum_eq_single ⟨S, h⟩ (fun _ _ n => by simp [Subtype.coe_ne_coe.mpr n]) yM]; simp
  · exact SZ fun T _ => by simp [show T.1 ≠ S from (h <| · ▸ T.2)]
private lemma eY {p : ℕ} (v : a8 K ι) (S : Finset ι) (a : #S = p) :
  aj B p v (B ∘ S.orderEmbOfFin a) = v S := by
  refine (map_sum (AddMonoidHom.mk' (fun φ : Cochain K L p => φ (B ∘ S.orderEmbOfFin a))
    fun _ _ => rfl) (fun T : {T // #T = p} => v T.1 • bF B T.1 p T.2) univ).trans ?_
  simp only [AddMonoidHom.mk'_apply, AY, smul_eq_mul, cG B _ _ (S.orderEmbOfFin a).strictMono, IU]
  rw [sum_eq_single ⟨S, a⟩ (fun _ _ n => by simp [Subtype.coe_ne_coe.mpr n]) yM]; simp
private lemma cD (p : ℕ) (v : a8 K ι) : dt B p (aj B p v) = aw K p v :=
  funext fun S => by by_cases h : #S = p <;> simp [dt, aw, h, eY]
private lemma bQ (p : ℕ) (φ : Cochain K L p) : aj B p (dt B p φ) = φ :=
  gg B fun S hp => by rw [eY]; simp [dt, hp]
private lemma bm (p : ℕ) (φ : Cochain K L p) : aw K p (dt B p φ) = dt B p φ := funext fun _ => by
  dsimp [aw, dt]; split_ifs <;> rfl
private lemma e6 {p q : ℕ} {u w : a8 K ι} (hu : aw K p u = u) (hw : aw K q w = w) :
  aj B (p + q) (spMul K id u w) = zM p q (aj B p u) (aj B q w) :=
  let F := aj B (p + q) ∘ₗ (spMul K id).flip w; let G := (zM p q).flip (aj B q w) ∘ₗ aj B p
  (by
  refine (bN (F := F) (G := G) (fun S hS => ?_) hu : F u = G u)
  let F' := aj B (p + q) ∘ₗ spMul K id (O K S); let G' := zM p q (aj B p (O K S)) ∘ₗ aj B q
  exact (bN (F := F') (G := G') (fun T hT => gg B fun U hU => by
        dsimp [F', G']; rw [bU, dif_pos hS, bU, dif_pos hT, bM]; let f := U.orderEmbOfFin hU
        have ht : ∀ σ ∈ univ.filter (IsShuffle p q),
            bF B S p hS (fun i => (B ∘ f) (σ (castAdd q i))) *
              bF B T q hT (fun j => (B ∘ f) (σ (natAdd p j))) =
            if S = univ.image (f <| σ <| castAdd q ·) ∧
              T = univ.image (f <| σ <| natAdd p ·) then 1 else 0 := fun σ hσ => by
          change bF B S p hS (B ∘ _) * bF B T q hT (B ∘ _) = _
          rw [cG B S hS (f := (f <| σ <| castAdd q ·)) (f.strictMono.comp (z1.mp hσ).2.1),
            cG B T hT (f := (f <| σ <| natAdd p ·))
              (f.strictMono.comp (z1.mp hσ).2.2)]; split_ifs <;> simp_all
        symm; change wedgeRaw _ _ (B ∘ f) = _; rw [wedgeRaw]; by_cases h : Disjoint S T ∧ S ∪ T = U
        · obtain ⟨σ₀, hs₀, hL, hR, hsgn⟩ := ft hS hT hU h.1 h.2
          rw [if_pos h.1, MS, bU, dif_pos (h.2.symm ▸ hU), AY, smul_eq_mul, cG B _ _ f.strictMono,
            IU, if_pos h.2, M2,
            sum_eq_single σ₀ (fun σ hσ hne => ?_) (by simp [hs₀]), ht σ₀ (by simp [hs₀]), if_pos,
            M2, hsgn]
          · dsimp only [f]; simp_rw [hL, hR]
            exact ⟨(IU ..).symm, (IU ..).symm⟩
          · rw [ht σ hσ, if_neg fun c => hne <| EX <| Fin.addCases
              (fun i => f.injective ((CF (aZ hS
                (f.strictMono.comp (z1.mp hσ).2.1) c.1.symm) i).symm.trans (hL i).symm))
              fun j => f.injective ((CF (aZ hT
                (f.strictMono.comp (z1.mp hσ).2.2) c.2.symm) j).symm.trans (hR j).symm), M0]
        · refine (SZ fun σ hσ => ?_).trans (by
            by_cases hd : Disjoint S T
            · rw [if_pos hd, MS, bU, dif_pos
                (by rw [CU hd, hS, hT]), AY, cG B _ _ f.strictMono, IU]
              simp [show S ∪ T ≠ U from (h ⟨hd, ·⟩)]
            · simp [hd])
          rw [ht σ hσ, if_neg, M0]; rintro ⟨rfl, rfl⟩
          refine h ⟨DL.mpr fun _ m1 m2 => ?_, ext fun x => ⟨?_, fun m => ?_⟩⟩
          · obtain ⟨_, _, rfl⟩ := z3.mp m1; obtain ⟨_, _, e⟩ := z3.mp m2
            have := congrArg Fin.val (σ.injective (f.injective e))
            simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
          · simp only [mem_union, mem_image, MU, true_and]
            rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact orderEmbOfFin_mem ..
          · obtain ⟨k, rfl⟩ : x ∈ Set.range f := by rwa [RO]
            obtain ⟨i, e⟩ | ⟨j, e⟩ : (∃ i, castAdd q i = σ.symm k) ∨ ∃ j, natAdd p j = σ.symm k :=
              Fin.addCases (fun i => .inl ⟨i, rfl⟩) (fun j => .inr ⟨j, rfl⟩) (σ.symm k)
            · exact mem_union_left _ (z3.mpr ⟨i, MU i, by rw [e, σ.apply_symm_apply]⟩)
            · exact zE _ (z3.mpr
                ⟨j, MU j, by rw [e, σ.apply_symm_apply]⟩)) hw : F' w = G' w))
private lemma bG {p : ℕ} {v : a8 K ι} (hv : aw K p v = v) :
  aj B (p + 1) (ap B v) = yL K L p (aj B p v) :=
  let F := aj B (p + 1) ∘ₗ ap B; let G := yL K L p ∘ₗ aj B p
  (bN (F := F) (G := G) (fun S hp => by
      dsimp [F, G]; rw [bU, dif_pos hp]; rcases p with _ | p
      · simp [differential, show ap B (O K S) = 0 by
          rw [card_eq_zero.mp hp]; simp [ap, ag]]
      · refine gg B fun U hU => ?_; rw [eY]; let u := U.orderEmbOfFin hU
        have htm : ∀ {a b} (c), a < b → a5 K a (a5 K b (a3 K c (O K S))) U =
            if c ∈ S ∧ b ∉ S.erase c ∧ a ∉ S.erase c ∧ U = insert a (insert b (S.erase c)) then
              (shuffleSign {c} (S.erase c) * shuffleSign {b} (S.erase c) *
                shuffleSign {a} (insert b (S.erase c)) : K) else 0 := fun {a b} c hab => by
          rw [ag]; by_cases hc : c ∈ S; swap; · rw [if_neg hc, MZ, MZ, if_neg (hc ·.1)]; rfl
          rw [if_pos hc, MS, MS, aB]; by_cases hb : b ∈ S.erase c
          · rw [if_pos hb, MZ, smul_zero, if_neg (·.2.1 hb)]; rfl
          rw [if_neg hb, MS, aB]; by_cases ha : a ∈ S.erase c
          · rw [if_pos (mem_insert_of_mem ha), smul_zero, smul_zero, if_neg (·.2.2.1 ha)]; rfl
          rw [if_neg fun m => (z5.mp m).elim hab.ne ha]
          simp only [hc, hb, ha, not_false_eq_true, true_and, O, Pi.smul_apply, smul_eq_mul,
            mul_ite, M2, M0, MA]
        obtain ⟨F, hF⟩ : ∃ F : ι → ι → K,
          ∀ a b, F a b = ∑ c, bP B a b c * a5 K a (a5 K b (a3 K c (O K S))) U :=
          ⟨_, fun _ _ => rfl⟩
        have hsub {a b} (hl : a < b) (hn : ¬ (a ∈ U ∧ b ∈ U)) : F a b = 0 := (hF a b).trans <| SZ
          fun c _ => by rw [htm c hl, if_neg (by rintro ⟨_, _, _, rfl⟩; exact hn (by simp)), M0]
        have hsum : (∑ a, ∑ b with a < b, F a b) =
            ∑ r : Fin (p + 1), ∑ s ∈ Ici r, F (u r.castSucc) (u s.succ) := by
          trans ∑ ab ∈ (U ×ˢ U).filter (fun ab : ι × ι => ab.1 < ab.2), F ab.1 ab.2
          · simp only [sum_filter, sum_product]
            exact (sum_subset (subset_univ U) fun _ _ ha => SZ fun _ _ =>
              ite_eq_right_iff.mpr (hsub · (ha ·.1))).symm.trans (sum_congr rfl fun _ _ =>
              (sum_subset (subset_univ U) fun _ _ hb =>
                ite_eq_right_iff.mpr (hsub · (hb ·.2))).symm)
          · symm; rw [sum_sigma']; refine sum_bij (fun rs _ => (u rs.1.castSucc, u rs.2.succ))
              (fun _ h => z1.mpr ⟨mem_product.mpr ⟨orderEmbOfFin_mem ..,
                orderEmbOfFin_mem ..⟩, u.strictMono (Fin.castSucc_lt_succ_iff.mpr
                (mem_Ici.mp (mem_sigma.mp h).2))⟩)
              (fun _ _ _ _ e => Sigma.ext (Fin.castSucc_inj.mp (u.injective (congrArg Prod.fst e)))
                (heq_of_eq (Fin.succ_injective _ (u.injective (congrArg Prod.snd e)))))
              (fun ⟨a, b⟩ h => by
                obtain ⟨hm, hl⟩ := z1.mp h; obtain ⟨ha, hb⟩ := mem_product.mp hm
                obtain ⟨i, rfl⟩ : a ∈ Set.range u := by rwa [RO]
                obtain ⟨j, rfl⟩ : b ∈ Set.range u := by rwa [RO]
                have : i.1 < j.1 := u.lt_iff_lt.mp hl
                exact ⟨⟨⟨i.1, by omega⟩, ⟨j.1 - 1, by omega⟩⟩, mem_sigma.mpr ⟨MU _,
                  mem_Ici.mpr (Fin.le_def.mpr (by dsimp; omega))⟩,
                  PX rfl (congrArg u (FX (Nat.sub_add_cancel (by omega))))⟩)
              fun _ _ => rfl
        change ap B (O K S) U = ceRaw K (bF B S (p + 1) hp) (B ∘ u)
        rw [show ap B (O K S) U = -∑ a, ∑ b with a < b, F a b by
          simp only [ap, LN, Pi.neg_apply, LU, LS, LC, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, hF], hsum, ceRaw, ← sum_neg_distrib]
        refine sum_congr rfl fun r _ => ?_
        rw [← sum_neg_distrib]; refine sum_congr rfl fun s hs => ?_
        rw [hF]; have jd := mem_Ici.mp hs; let a := u r.castSucc; let b := u s.succ
        let T := (U.erase b).erase a
        have hab : a < b := u.strictMono (Fin.castSucc_lt_succ_iff.mpr jd)
        have je : a ∈ U.erase b := z4.mpr ⟨hab.ne, orderEmbOfFin_mem U hU _⟩; have hT : #T = p := by
          rw [CE je, CE (orderEmbOfFin_mem U hU _), hU]; rfl
        have q : U = insert a (insert b T) := by
          rw [insert_comm, IE je, IE (orderEmbOfFin_mem U hU _)]
        have jf := orderEmbOfFin_unique hT (f := fun t => u (r.castSucc.succAbove (s.succAbove t)))
          (fun t => by simp [T, a, b, u, Fin.succAbove_ne, fY jd t, orderEmbOfFin_mem])
          (u.strictMono.comp ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)))
        let w (y : L) : Fin (p + 1) → L := Fin.cases y (B ∘ T.orderEmbOfFin hT)
        let bw := bF B S (p + 1) hp; have jg : ∀ y, Function.update (w 0) 0 y = w y := fun _ =>
          funext (Fin.cases rfl fun _ => rfl)
        rw [show ceArg r s (B ∘ u) = Function.update (w 0) 0 (∑ c, bP B a b c • B c) from
            funext (Fin.cases (by simp [ceArg, w, bP, a, b, B.sum_repr])
              fun t => by simp [ceArg, w, CF jf t]),
          bw.map_update_sum, FM, ← sum_neg_distrib]
        refine sum_congr rfl fun c _ => ?_
        rw [bw.map_update_smul, smul_eq_mul, htm c hab, jg]
        have d : ∀ {V : Finset ι} {m} (hV : #V = m) (k : Fin m) x,
            V.orderEmbOfFin hV k = x → #{y ∈ V | y < x} = k.1 := fun {V _} hV k x hx => by
          rw [← V.map_orderEmbOfFin_univ hV, filter_map, card_map, ← Fin.card_Iio k]
          exact congrArg card (by ext; simp [← hx])
        by_cases hc : c ∈ S
        · let sE := S.orderEmbOfFin hp
          obtain ⟨k, hk⟩ : c ∈ Set.range sE := by rwa [RO]
          have z : #(S.erase c) = p := by rw [CE hc, hp]; rfl
          have jh := orderEmbOfFin_unique z (f := sE ∘ k.succAbove)
            (fun _ => by simp [sE, ← hk, Fin.succAbove_ne, orderEmbOfFin_mem])
            (sE.strictMono.comp (Fin.strictMono_succAbove k))
          have jc : bw (w (B c)) = if S.erase c = T then (-1 : K) ^ k.1 else 0 := by
            let M := Matrix.of fun i j => B.repr (w (B c) i) (sE j)
            change M.det = _; rw [Matrix.det_succ_row_zero, sum_eq_single k
              (fun j _ hj => by simp [M, w, ← hk, sE.injective.ne hj.symm]) yM,
              show (M.submatrix Fin.succ k.succAbove).det =
                bF B (S.erase c) p z (B ∘ T.orderEmbOfFin hT) from congrArg Matrix.det
                (Matrix.ext fun _ j => by simp [M, w, ← jh])]
            simp [M, w, hk, cG B _ z (T.orderEmbOfFin hT).strictMono]
          rw [jc]; by_cases g : S.erase c = T
          · have ec := d hp k c hk; rw [← IE hc, g, filter_insert] at ec
            have ea := d hU r.castSucc a rfl; rw [q, filter_insert] at ea
            have eb := d hU s.succ b rfl; rw [q, filter_insert, if_pos hab,
              CN (by simp [T, hab.ne]), filter_insert] at eb
            have jj (x : ι) (V : Finset ι) : shuffleInv {x} V = #{y ∈ V | y < x} := by
              simp [shuffleInv, singleton_product, filter_map]
            rw [if_pos ⟨hc, g.symm ▸ (notMem_erase b U <| mem_of_mem_erase ·),
              g.symm ▸ notMem_erase a _, g.symm ▸ q⟩, if_pos g]
            simp only [shuffleSign, g, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add, pow_one,
              jj, show #{y ∈ T | y < c} = k.1 by simpa using ec,
              show #{y ∈ insert b T | y < a} = r.1 by simpa using ea,
              show #{y ∈ T | y < b} = s.1 from Nat.succ.inj (by simpa using eb)]; ring
          · rw [if_neg fun ⟨_, h2, h3, h4⟩ => g (by
              simp [T, h4, insert_comm a b, hab.ne', h2, h3]), if_neg g]; ring
        · rw [if_neg (hc ·.1), show bw (w (B c)) = 0 from Matrix.det_eq_zero_of_row_eq_zero 0
            fun _ => by simp [w, show c ≠ _ from (hc <| · ▸ orderEmbOfFin_mem ..)]]; ring) hv :
      F v = G v)
private lemma cH {p : ℕ} {v : a8 K ι} (hv : aw K p v = v) : aw K (p + 1) (ap B v) = ap B v :=
  bN (F := (aw K _).comp (ap B)) (G := ap B) (fun S hS => by
    simp only [LC, ap, LN, map_neg, LU, map_sum, LS, MS, neg_inj]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => congrArg _ ?_
    by_cases hc : c ∈ S <;> by_cases hb : b ∈ S.erase c <;> by_cases ha : a ∈ insert b (S.erase c)
      <;> simp only [ag, aB, hc, hb, ha, ↓reduceIte, MZ, MS]
    rw [bW (by have := card_pos.mpr ⟨c, hc⟩; rw [CN ha, CN hb, card_erase_of_mem hc]; omega)]) hv
private lemma eF {p : ℕ} {u : a8 K ι} (w : a8 K ι) (hu : aw K p u = u) : ap B (spMul K id u w) =
    spMul K id (ap B u) w + ((-1 : K) ^ p) • spMul K id u (ap B w) := by
  have b : ∀ a (S : Finset ι) z, spMul K id (O K S) (a5 K a z) =
      ((-1 : K) ^ #S) • a5 K a (spMul K id (O K S) z) := fun a S z => by
    simp only [gh, ← d4 (K := K) (Φ := (id : Finset ι → _)) Function.injective_id (by simp)]
    by_cases c : a ∈ S
    · simp [bM, c]
    · simp [bM, c, union_comm S, smul_smul, cT (disjoint_singleton_right.mpr c)]
  refine bN (F := ap B ∘ₗ (spMul K id).flip w)
    (G := (spMul K id).flip w ∘ₗ ap B + (-1 : K) ^ p • (spMul K id).flip (ap B w))
    (fun S d => ?_) hu
  subst d; dsimp; simp only [ap, LN, map_neg, smul_neg, ← neg_add, neg_inj,
    LU, map_sum, smul_sum, ← SA, LS, MS, LC]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [smul_comm ((-1 : K) ^ #S), ← smul_add]; refine congrArg _ ?_
  simp only [gX, MD, MS, b, eD, SM,
    show (-1 : K) ^ #S * (-1) ^ #S = 1 by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow],
    M2]
private lemma fy (v : a8 K ι) : ap B (ap B v) = 0 :=
  have e : ∀ a : ι, ap B (ap B (O K {a})) = 0 := fun a => by
    have b := bW (K := K) (card_singleton a); have c := cH B b
    rw [← cH B c, ← cD B 3, bG B c, bG B b,
      show yL K L 2 _ = 0 from AlternatingMap.ext fun x => ?_, MZ]
    have hd : ∀ y : Fin 2 → L, yL K L 1 (aj B 1 (O K {a})) y = -B.coord a ⁅y 0, y 1⁆ := fun y => by
      change ceRaw K _ y = _; rw [ceRaw, Fin.sum_univ_one, show Ici (0 : Fin 1) = {0} by
        ext i; fin_cases i; simp, sum_singleton, bU, dif_pos (card_singleton a)]
      change (-1 : K) ^ 1 * (Matrix.of fun _ _ : Fin 1 => _).det = _
      simp [Matrix.det_unique, ceArg, orderEmbOfFin_singleton]
    change ceRaw K _ x = 0; rw [ceRaw, Fin.sum_univ_two, show Ici (0 : Fin 2) = univ from
      eq_univ_of_forall fun i => mem_Ici.mpr i.zero_le, Fin.sum_univ_two,
      show Ici (1 : Fin 2) = {1} by ext i; fin_cases i <;> simp, sum_singleton, hd, hd, hd]
    change (-1 : K) ^ 1 * -B.coord a ⁅⁅x 0, x 1⁆, x 2⁆ + (-1) ^ 2 * -B.coord a ⁅⁅x 0, x 2⁆, x 1⁆ +
      (-1) ^ 3 * -B.coord a ⁅⁅x 1, x 2⁆, x 0⁆ = 0
    rw [← lie_skew ⁅x 0, x 2⁆, ← lie_skew ⁅x 1, x 2⁆, leibniz_lie (x 0) (x 1) (x 2), map_neg,
      map_neg, MD]; ring
  (by
  refine bz (F := ap B ∘ₗ ap B) (G := 0) (fun S => ?_) v
  induction S using Finset.induction_on with
  | empty => simp [show ap B (O K ∅) = 0 by simp [ap, ag]]
  | insert a T ha ih =>
    have d := bW (K := K) (card_singleton a); dsimp at ih ⊢
    rw [show O K (insert a T) = (shuffleSign {a} T : K) • spMul K id (O K {a})
      (O K T) by simp [bM, ha, SM, ← CM, au]]
    simp [eF B _ d, eF B _ (cH B d), e a, ih])
end ExtCalc
section WedgeThms
variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
variable (K L) in
theorem differential_comp_differential (p : ℕ) :
    (differential K L (p + 1)).comp (differential K L p) = 0 := LinearMap.ext fun f => by
  let B := finBasis K L; have hf := bm B p f
  change differential K L (p + 1) (differential K L p f) = 0
  rw [← bQ B p f, ← bG B hf, ← bG B (cH B hf), fy, map_zero]
private lemma cJ {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) :
  zM p q f g = aj (finBasis K L) (p + q)
    (spMul K id (dt (finBasis K L) p f) (dt (finBasis K L) q g)) := by
  rw [e6 _ (bm ..) (bm ..), bQ, bQ]

theorem differential_cochainWedge {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) :
    differential K L (p + q) (cochainWedge _ _ f g) =
      (cochainWedge _ _ (differential K L p f) g).domDomCongr
        (finCongr (Nat.add_right_comm p 1 q)) + ((-1 : K) ^ p) •
        (cochainWedge _ _ f (differential K L q g)).domDomCongr
          (finCongr (Nat.add_assoc p q 1).symm) := by
  let B := finBasis K L; have a := bm B p f; have b := bm B q g
  rw [cJ f g, ← bG B (eE a b), eF B _ a, MD, MS, ← cX B (Nat.add_right_comm p 1 q),
    ← cX B (Nat.add_assoc p q 1).symm, e6 B (cH B a) b, e6 B a (cH B b), bG B a, bG B b, bQ, bQ]

theorem cochainWedge_assoc {p q r : ℕ} (f : Cochain K L p) (g : Cochain K L q)
    (h : Cochain K L r) :
    (cochainWedge _ _ (cochainWedge _ _ f g) h).domDomCongr (finCongr (Nat.add_assoc p q r)) =
      cochainWedge _ _ f (cochainWedge _ _ g h) := by
  rw [cJ f g, cJ _ h, cJ g h, cJ f _, cD, cD, eE (bm ..) (bm ..), eE (bm ..) (bm ..), cX,
    d4 Function.injective_id (by simp)]

theorem cochainWedge_comm {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) :
    cochainWedge _ _ g f =
      ((-1 : K) ^ (p * q)) • (cochainWedge _ _ f g).domDomCongr (finCongr (Nat.add_comm p q)) := by
  rw [cJ g f, cJ f g, cX, ← MS]; let c : K := (-1) ^ (p * q); let w := dt (finBasis K L) q g
  let F := spMul K id w; let G := c • (spMul K id).flip w
  refine congrArg _ (bN (F := F) (G := G) (fun S a => ?_) (bm ..) : F _ = G _)
  let F' := (spMul K id).flip (O K S); let G' := c • spMul K id (O K S)
  refine (bN (F := F') (G := G') (fun T b => ?_) (bm ..) : F' w = G' w)
  dsimp [F', G']; by_cases hd : Disjoint S T
  · simp [c, bM, hd, hd.symm, Finset.union_comm T S, cT hd.symm, a, b, smul_smul, mul_comm q p]
  · simp [bM, hd, show ¬Disjoint T S from (hd ·.symm)]
end WedgeThms
section Cup
variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
def Cocycle (p : ℕ) : Submodule K (Cochain K L p) := LinearMap.ker (differential K L p)
def Coboundary : (p : ℕ) → Submodule K (Cochain K L p)
  | 0 => ⊥
  | p + 1 => LinearMap.range (differential K L p)
abbrev LieCohomology (p : ℕ) : Type (max u v) := ↥((Cocycle K L p).map (Coboundary K L p).mkQ)
private abbrev zN := @LieCohomology
noncomputable instance instAddCommGroupLieCohomology (p : ℕ) :
    AddCommGroup (LieCohomology K L p) := ((Cocycle K L p).map (Coboundary K L p).mkQ).addCommGroup
noncomputable instance instModuleLieCohomology (p : ℕ) : Module K (LieCohomology K L p) :=
  ((Cocycle K L p).map (Coboundary K L p).mkQ).module
variable {K L}
def cohomologyMk {p : ℕ} (f : Cocycle K L p) : LieCohomology K L p :=
  ⟨Submodule.Quotient.mk f.1, ⟨f.1, f.2, rfl⟩⟩
private abbrev yN := @cohomologyMk
private lemma cN {p : ℕ} (x : zN K L p) : ∃ f, yN f = x :=
  let ⟨f, hf, hx⟩ := x.2; ⟨⟨f, hf⟩, SX hx⟩
private lemma fz {m n : ℕ} (h : m = n) (f : Cocycle K L m) (g : Cocycle K L n)
  (a : f.1.domDomCongr (finCongr h) = g.1) :
  GM m (yN f) = GM n (yN g) := by
  subst h; exact congrArg (GM m <| yN ·) (SX a)
private lemma g5 {m n : ℕ} (h : m = n) {f : Cochain K L m} (hf : f ∈ Coboundary K L m) :
  f.domDomCongr (finCongr h) ∈ Coboundary K L n := by subst h; exact hf
variable [FiniteDimensional K L]
private lemma bR {p q : ℕ} (f : Cocycle K L p) (g : Cocycle K L q) :
  zM _ _ f.1 g.1 ∈ Cocycle K L (p + q) := by
  change differential K L _ _ = 0; rw [differential_cochainWedge,
    show differential K L p f.1 = 0 from f.2, show differential K L q g.1 = 0 from g.2]; simp
lemma eV (p q : ℕ) (f : Cocycle K L p) :
    Coboundary K L q ≤ LinearMap.ker ((Coboundary K L (p + q)).mkQ ∘ₗ cochainWedge p q f.1) :=
  fun _ hg => (mk_eq_zero _).mpr <| by
    rcases q with _ | q
    · simp [(Submodule.mem_bot K).mp hg]
    · obtain ⟨w, rfl⟩ := hg
      have hm : (-1 : K) ^ p • differential K L (p + q) (cochainWedge _ _ f.1 w) ∈
          Coboundary K L _ := Submodule.smul_mem _ _ ⟨_, rfl⟩
      rw [differential_cochainWedge, show differential K L p f.1 = 0 from f.2] at hm
      simpa [smul_smul, ← pow_add, ← two_mul, pow_mul] using g5 (Nat.add_assoc p q 1) hm
lemma gr (p q : ℕ) (f : Cocycle K L p) (y : LieCohomology K L q) :
    (liftQ (Coboundary K L q) ((Coboundary K L (p + q)).mkQ ∘ₗ cochainWedge p q f.1)
      (eV p q f) ∘ₗ ((Cocycle K L q).map (Coboundary K L q).mkQ).subtype) y ∈
      (Cocycle K L (p + q)).map (Coboundary K L (p + q)).mkQ :=
  let ⟨g, hg, hy⟩ := y.2; ⟨_, bR f ⟨g, hg⟩, by simp [← hy]⟩
noncomputable def cohomologyCupRightFun (p q : ℕ) (f : Cocycle K L p) :
    LieCohomology K L q →ₗ[K] LieCohomology K L (p + q) :=
  LinearMap.codRestrict ((Cocycle K L (p + q)).map (Coboundary K L (p + q)).mkQ)
    (liftQ (Coboundary K L q) ((Coboundary K L (p + q)).mkQ ∘ₗ cochainWedge p q f.1)
      (eV p q f) ∘ₗ ((Cocycle K L q).map (Coboundary K L q).mkQ).subtype)
    (gr p q f)
lemma eX (p q : ℕ) : (∀ f₁ f₂, cohomologyCupRightFun p q (f₁ + f₂) =
      cohomologyCupRightFun (K := K) (L := L) p q f₁ + cohomologyCupRightFun p q f₂) ∧
    ∀ (c : K) (f : Cocycle K L p), cohomologyCupRightFun p q (c • f) =
      c • cohomologyCupRightFun p q f :=
  ⟨fun f₁ f₂ => LinearMap.ext fun y => by
    obtain ⟨g, rfl⟩ := cN y; exact Subtype.ext ((Submodule.Quotient.eq _).mpr <| by
      change cochainWedge p q (f₁.1 + f₂.1) g.1 - (_ + _) ∈ _; simp),
   fun c f => LinearMap.ext fun y => by
    obtain ⟨g, rfl⟩ := cN y; exact Subtype.ext ((Submodule.Quotient.eq _).mpr <| by
      change cochainWedge p q (c • f.1) g.1 - c • _ ∈ _; simp)⟩
noncomputable def cohomologyCupRight (p q : ℕ) :
    Cocycle K L p →ₗ[K] LieCohomology K L q →ₗ[K] LieCohomology K L (p + q) :=
  ⟨⟨cohomologyCupRightFun p q, (eX p q).1⟩, (eX p q).2⟩
lemma f9 (p q : ℕ) (f₁ f₂ : Cocycle K L p)
    (h : (Coboundary K L p).mkQ f₁.1 = (Coboundary K L p).mkQ f₂.1) :
    cohomologyCupRight p q f₁ = cohomologyCupRight p q f₂ := LinearMap.ext fun y => by
  obtain ⟨g, rfl⟩ := cN y; refine Subtype.ext ((Submodule.Quotient.eq _).mpr ?_)
  have hf : f₁.1 - f₂.1 ∈ Coboundary K L p := (Submodule.Quotient.eq _).mp h
  change cochainWedge p q f₁.1 g.1 - cochainWedge p q f₂.1 g.1 ∈ _
  rw [← LinearMap.map_sub₂]; cases p with
  | zero => simp [(Submodule.mem_bot K).mp hf]
  | succ p =>
    obtain ⟨u, hu⟩ := hf; rw [← hu]
    have hm : differential K L (p + q) (cochainWedge _ _ u g.1) ∈ Coboundary K L _ := ⟨_, rfl⟩
    simp only [differential_cochainWedge, show differential K L q g.1 = 0 from g.2, map_zero,
      AlternatingMap.domDomCongr_zero, smul_zero, add_zero] at hm
    have hc := g5 (Nat.add_right_comm p 1 q).symm hm
    rwa [show ((cochainWedge _ _ _ g.1).domDomCongr _).domDomCongr _ = _ from
      AlternatingMap.ext fun _ => rfl] at hc
noncomputable def cohomologyCup (p q : ℕ) :
    LieCohomology K L p →ₗ[K] LieCohomology K L q →ₗ[K] LieCohomology K L (p + q) :=
  let r := cohomologyCupRight (K := K) (L := L) p q; let m := (Coboundary K L p).mkQ
  let w (x : LieCohomology K L p) : Cocycle K L p := ⟨x.2.choose, x.2.choose_spec.1⟩
  ⟨⟨fun x => r (w x), fun x y => (f9 p q (w (x + y)) (w x + w y) ((x + y).2.choose_spec.2.trans
    ((congrArg₂ (· + ·) x.2.choose_spec.2.symm y.2.choose_spec.2.symm).trans
      (map_add m (w x).1 (w y).1).symm))).trans (map_add r (w x) (w y))⟩,
   fun c x => (f9 p q (w (c • x)) (c • w x) ((c • x).2.choose_spec.2.trans
    ((congrArg (c • ·) x.2.choose_spec.2.symm).trans (map_smul m c (w x).1).symm))).trans
      (map_smul r c (w x))⟩
private lemma bD (p q : ℕ) (f : Cocycle K L p) (g : Cocycle K L q) :
  cohomologyCup p q (yN f) (yN g) = yN ⟨zM p q f.1 g.1, bR f g⟩ :=
  DFunLike.congr_fun (f9 p q _ f (yN f).2.choose_spec.2) (yN g)
end Cup
section GradedAlg
variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
abbrev CohomologyAlgebra : Type (max u v) := ⨁ p : ℕ, LieCohomology K L p
private abbrev yF := @CohomologyAlgebra
def cohomologyOne : LieCohomology K L 0 := cohomologyMk ⟨cochainOne K L, rfl⟩
def cohomologyAlgebraMap : K →+ LieCohomology K L 0 :=
  ⟨⟨(· • cohomologyOne K L), zero_smul K _⟩, fun a b => add_smul a b _⟩
noncomputable instance instGNonUnitalNonAssocSemiringLieCohomology [FiniteDimensional K L] :
    DirectSum.GNonUnitalNonAssocSemiring (fun p : ℕ => LieCohomology K L p) where
  mul a b := cohomologyCup _ _ a b
  mul_zero _ := map_zero _
  zero_mul := LinearMap.map_zero₂ (cohomologyCup _ _)
  mul_add _ := map_add _
  add_mul := LinearMap.map_add₂ (cohomologyCup _ _)
instance instGOneLieCohomology : GradedMonoid.GOne (fun p : ℕ => LieCohomology K L p) :=
  ⟨cohomologyOne K L⟩
noncomputable def cohomologyOf (p : ℕ) : LieCohomology K L p →ₗ[K] CohomologyAlgebra K L :=
  lof K ℕ (fun q => LieCohomology K L q) p
variable {K L} [FiniteDimensional K L]
private lemma g6 {p : ℕ} (c : K) (f : Cochain K L p) :
  (zM 0 p (c • cochainOne K L) f).domDomCongr (finCongr (Nat.zero_add p)) = c • f := by
  rw [LinearMap.map_smul₂, AlternatingMap.domDomCongr_smul, cJ, cX,
    show dt (finBasis K L) 0 (cochainOne K L) = O K ∅ from funext fun S =>
      by by_cases h : S = ∅ <;> simp [dt, O, h, cochainOne],
    bz (F := spMul K id (O K ∅)) (G := .id)
      (fun _ => by simp [bM, shuffleSign, shuffleInv]), LinearMap.id_apply,
    bQ]
lemma dh (c : K) (p : ℕ) (x : LieCohomology K L p) :
    GradedMonoid.mk (0 + p) (cohomologyCup 0 p (c • cohomologyOne K L) x) =
      GradedMonoid.mk p (c • x) := by
  obtain ⟨f, rfl⟩ := cN x
  change GM _ (cohomologyCup 0 p (cohomologyMk (c • ⟨cochainOne K L, rfl⟩)) _) =
    GM p (cohomologyMk (c • f))
  rw [bD]; exact fz (Nat.zero_add p) _ _ (g6 c f.1)
lemma ez (c : K) (p : ℕ) (x : LieCohomology K L p) :
    GradedMonoid.mk (p + 0) (cohomologyCup p 0 x (c • cohomologyOne K L)) =
      GradedMonoid.mk p (c • x) := by
  obtain ⟨f, rfl⟩ := cN x
  change GM _ (cohomologyCup p 0 _ (cohomologyMk (c • ⟨cochainOne K L, rfl⟩))) =
    GM p (cohomologyMk (c • f))
  rw [bD]; refine fz (Nat.add_zero p) _ _ ?_; change cochainWedge p 0 f.1 _ = c • f.1
  rw [cochainWedge_comm, M1, pow_zero, one_smul]; exact g6 c f.1
lemma gV (a b c : GradedMonoid fun p : ℕ => LieCohomology K L p) :
    GradedMonoid.mk (a.1 + b.1 + c.1)
      (cohomologyCup (a.1 + b.1) c.1 (cohomologyCup a.1 b.1 a.2 b.2) c.2) =
    GradedMonoid.mk (a.1 + (b.1 + c.1))
      (cohomologyCup a.1 (b.1 + c.1) a.2 (cohomologyCup b.1 c.1 b.2 c.2)) := by
  obtain ⟨f, e1⟩ := cN a.2; obtain ⟨g, e2⟩ := cN b.2; obtain ⟨h, e3⟩ := cN c.2
  simp only [← e1, ← e2, ← e3, bD]; exact fz (Nat.add_assoc ..) _ _ (cochainWedge_assoc f.1 g.1 h.1)

theorem cohomologyAlgebra_gradedComm {p q : ℕ} (x : LieCohomology K L p)
    (y : LieCohomology K L q) : cohomologyOf K L q y * cohomologyOf K L p x =
      ((-1 : K) ^ (p * q)) • (cohomologyOf K L p x * cohomologyOf K L q y) := by
  obtain ⟨f, rfl⟩ := cN x; obtain ⟨g, rfl⟩ := cN y
  rw [cohomologyOf, cohomologyOf, lof_eq_of, lof_eq_of, of_mul_of, of_mul_of]
  change DirectSum.of (zN K L) (q + p)
      (cohomologyCup q p (cohomologyMk g) (cohomologyMk f)) =
    ((-1 : K) ^ (p * q)) • DirectSum.of (zN K L) (p + q)
      (cohomologyCup p q (cohomologyMk f) (cohomologyMk g))
  rw [bD, bD, ← DirectSum.of_smul (R := K) (M := zN K L)]
  exact DirectSum.of_eq_of_gradedMonoid_eq (fz (Nat.add_comm p q)
    (((-1 : K) ^ (p * q)) • (⟨_, bR f g⟩ : Cocycle K L (p + q))) (⟨_, bR g f⟩ : Cocycle K L (q + p))
    (AlternatingMap.ext fun t => (DFunLike.congr_fun (cochainWedge_comm f.1 g.1) t).symm)).symm
variable (K L)
noncomputable instance instGRingLieCohomology :
    DirectSum.GRing (fun p : ℕ => LieCohomology K L p) where
  one := cohomologyOne K L
  one_mul := fun ⟨p, x⟩ => one_smul K (cohomologyOne K L) ▸
    (dh 1 p x).trans (congrArg _ (one_smul K x))
  mul_one := fun ⟨p, x⟩ => one_smul K (cohomologyOne K L) ▸
    (ez 1 p x).trans (congrArg _ (one_smul K x))
  mul_assoc := gV
  natCast n := (n : K) • cohomologyOne K L
  natCast_zero := (congrArg (· • _) Nat.cast_zero).trans (zero_smul K _)
  natCast_succ n := (congrArg (· • _) (Nat.cast_succ n)).trans
    ((add_smul (n : K) 1 _).trans (congrArg _ (one_smul K _)))
  intCast n := (n : K) • cohomologyOne K L
  intCast_ofNat n := congrArg (· • _) (Int.cast_natCast n)
  intCast_negSucc_ofNat n := (congrArg (· • _) (Int.cast_negSucc n)).trans (neg_smul _ _)
noncomputable instance instGAlgebraLieCohomology :
    DirectSum.GAlgebra K (fun p : ℕ => LieCohomology K L p) where
  toFun := cohomologyAlgebraMap K L
  map_one := one_smul K _
  map_mul a b := (congrArg (GradedMonoid.mk 0) (mul_smul a b _)).trans
    (dh a 0 (b • cohomologyOne K L)).symm
  commutes c := fun ⟨p, x⟩ => (dh c p x).trans (ez c p x).symm
  smul_def c := fun ⟨p, x⟩ => (dh c p x).symm
noncomputable def cohomologyDeg (p : ℕ) : Submodule K (CohomologyAlgebra K L) where
  carrier := Set.range (cohomologyOf K L p)
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, (map_add _ x y).trans (congrArg₂ _ hx hy)⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := fun c _ ⟨x, hx⟩ => ⟨c • x, (map_smul _ c x).trans (congrArg (c • ·) hx)⟩
end GradedAlg
structure GradedAlgEquiv (K : Type*) [CommSemiring K]
    {A : Type*} [Ring A] [Algebra K A] (Adeg : ℕ → Submodule K A)
    {B : Type*} [Ring B] [Algebra K B] (Bdeg : ℕ → Submodule K B) extends A ≃ₐ[K] B where
  map_mem_deg : ∀ (p : ℕ) (a : A), a ∈ Adeg p ↔ toAlgEquiv a ∈ Bdeg p
open Finset in
open scoped Classical in
private lemma dy {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {ι W : Type*} [Fintype ι] [LinearOrder ι] [Fintype W] [DecidableEq W]
  (B : Basis ι K L) (Φ : W → Finset ι) (hΦ : Injective Φ)
  (w₁ : W) (hw₁ : Φ w₁ = ∅) (δ : a8 K ι →ₗ[K] a8 K ι)
  (hδ_deg : ∀ p v, aw K (p + 1) v = v → aw K p (δ v) = δ v) (μ : Finset ι → K)
  (jv : ∀ S, ap B (δ (O K S)) + δ (ap B (O K S)) = μ S • O K S)
  (jt : ∀ S, μ S = 0 ↔ ∃ w, Φ w = S) (ju : ∀ w, ap B (O K (Φ w)) = 0) :
  ∃ e : yH K W ≃ₗ[K] yF K L, (∀ w, ∃ hc : aj B (Φ w).card (O K (Φ w)) ∈ Cocycle K L (Φ w).card,
      e (spBasis K w) = cohomologyOf K L (Φ w).card (yN ⟨_, hc⟩)) ∧
    e (spBasis K w₁) = 1 ∧ ∀ a b, e (spMul K Φ a b) = e a * e b :=
  let D := ap B
  have ⟨k, hk⟩ : ∃ k : (Finset ι → K) → a8 K ι →ₗ[K] a8 K ι,
      ∀ r v S, k r v S = r S * v S := ⟨fun r => ⟨⟨fun v S => r S * v S,
      fun _ _ => funext fun _ => mul_add ..⟩, fun _ _ => funext fun _ => mul_left_comm ..⟩,
      fun _ _ _ => rfl⟩
  let G := k fun S => (μ S)⁻¹; let Ph := k fun S => if μ S = 0 then 1 else 0
  have s : ∀ r T, k r (O K T) = r T • O K T := fun _ T =>
    funext fun S => by
      rw [hk]; by_cases h : S = T <;> simp only [O, Pi.smul_apply, smul_eq_mul, h, ↓reduceIte,
        M2, M0]
  have hL : ∀ v, D (δ v) + δ (D v) = k μ v :=
    bz (F := D ∘ₗ δ + δ ∘ₗ D) fun S => (jv S).trans (s μ S).symm
  have jg : ∀ v, D (k μ v) = k μ (D v) := fun _ => by simp [← hL, D, fy]
  have z : ∀ v, v = Ph v + (D (δ (G v)) + δ (D (G v))) := fun v => funext fun S => by
    rw [Pi.add_apply, hL (G v)]; by_cases h : μ S = 0 <;> simp [Ph, G, hk, h]
  have jj : ∀ v, D (G v) = G (D v) := bz (F := D ∘ₗ G) (G := G ∘ₗ D) fun T => funext fun S => by
      have h := CF (jg (O K T)) S; simp only [LC, G, s, MS, hk, Pi.smul_apply, smul_eq_mul] at h ⊢
      exact (eq_or_ne (D (O K T) S) 0).elim (by simp [·]) (by rw [mul_right_cancel₀ · h])
  have jc : ∀ {p v}, aw K p v = v → D v = 0 →
      aj B p (v - Ph v) ∈ Coboundary K L p := fun {p v} hv hDv => by
    rcases p with _ | p
    · simp [show v - Ph v = 0 from funext fun S => by by_cases h : #S = 0 <;>
        simp [Ph, hk, card_eq_zero.mp, (jt ∅).mpr ⟨w₁, hw₁⟩, e5 hv, h]]
    · exact ⟨_, (bG B (hδ_deg p (G v) <| funext fun S => by
        change (if #S = p + 1 then (G v) S else 0) = (G v) S
        by_cases h : #S = p + 1 <;> [exact if_pos h;
          rw [if_neg h, hk, e5 hv h, M0]])).symm.trans
        (congrArg _ (by simpa [jj v, hDv] using (sub_eq_of_eq_add' (z v)).symm))⟩
  let jm (p : ℕ) : Cocycle K L p →ₗ[K] zN K L p :=
    { toFun := yN, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let q (p : ℕ) := cohomologyOf K L p ∘ₗ jm p
  have jd : ∀ {p} (f : Cocycle K L p), f.1 ∈ Coboundary K L p → q p f = 0 := fun _ h =>
    (congrArg (cohomologyOf K L _) (SX ((mk_eq_zero _).mpr h))).trans
      (cohomologyOf K L _).map_zero
  have hm : ∀ {p v}, aw K p v = v → D v = 0 → aj B p v ∈ Cocycle K L p :=
    fun hp hD => show differential K L _ _ = 0 by rw [← bG B hp, hD, MZ]
  have g : ∀ w, _ ∈ Cocycle K L #(Φ w) := fun w => hm (bW rfl) (ju w)
  have ⟨d, hd⟩ : ∃ d : yH K W →ₗ[K] yF K L, ∀ a, d a = ∑ w, a w • q _ ⟨_, g w⟩ :=
    ⟨⟨⟨fun a => ∑ w, a w • q _ ⟨_, g w⟩, fun _ _ => by simp only [Pi.add_apply, add_smul, SA]⟩,
      fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]; rfl⟩, fun _ => rfl⟩
  have j (w) : d (spBasis K w) = q _ ⟨_, g w⟩ := by
    rw [hd]; simp only [spBasis, ite_smul, one_smul, zero_smul, sum_ite_eq', MU, ↓reduceIte]
  let t (p : ℕ) (w : W) : Cochain K L p →ₗ[K] K :=
    if #(Φ w) = p then LinearMap.proj (Φ w) ∘ₗ dt B p else 0
  have ⟨inv, hinv⟩ : ∃ inv : yF K L →ₗ[K] yH K W,
      ∀ p (f : Cocycle K L p), inv (lof K ℕ _ p (yN f)) = fun w => t p w f.1 :=
    ⟨toModule K ℕ (yH K W) fun p =>
    (liftQ (Coboundary K L p) (LinearMap.pi (t p)) fun _ hf =>
      LinearMap.mem_ker.mpr <| funext fun w => by
        dsimp [t]; split_ifs
        · rcases p with _ | p
          · simp [(Submodule.mem_bot K).mp hf]
          · obtain ⟨u, rfl⟩ := hf; have hu := bm B p u; dsimp
            rw [← bQ B p u, ← bG B hu, cD, cH B hu, show D _ = _ from congrArg D (z _), MD, hL, jg,
              show D (Ph _) = 0 from bz (F := D ∘ₗ Ph) (G := 0) (fun S => by
                change ap B (Ph (O K S)) = 0; rw [s]; by_cases h : μ S = 0 <;>
                  [obtain ⟨_, rfl⟩ := (jt S).mp h; skip] <;>
                  simp only [h, ↓reduceIte, one_smul, zero_smul, ju, MZ]) _]
            rw [zero_add]; change k μ _ (Φ w) = 0; rw [hk, (jt _).mpr ⟨w, rfl⟩, M1]
        · rfl) ∘ₗ ((Cocycle K L p).map (Coboundary K L p).mkQ).subtype,
    fun p _ => toModule_lof K p _⟩
  have jn : d.comp inv = .id := LX fun x => by
    induction x using DirectSum.induction_on with
    | zero => exact (d.comp inv).map_zero
    | add _ _ e1 e2 => rw [MD, e1, e2]; rfl
    | of p y =>
      obtain ⟨f, rfl⟩ := cN y; let v := dt B p f.1; have hv : aw K p v = v := bm B p f.1
      have hDv : D v = 0 := by
        rw [← cH B hv, ← cD B _, bG B hv, bQ, show differential K L p f.1 = 0 from f.2, MZ]
      have jp : Ph v = ∑ w with #(Φ w) = p, v (Φ w) • O K (Φ w) := funext fun S => by
        simp only [Ph, hk, jt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, O]; split_ifs with h
        · obtain ⟨w, rfl⟩ := h; rw [M3]; by_cases hc : #(Φ w) = p
          · rw [sum_eq_single w (fun _ _ n => by simp [hΦ.ne n.symm]) (by simp [hc])]; simp
          · rw [e5 hv hc, SZ fun _ m =>
              by simp [show Φ w ≠ Φ _ from fun e => hc (e.symm ▸ (z1.mp m).2)]]
        · simp [show ∀ w, S ≠ Φ w from fun w e => h ⟨w, e.symm⟩]
      rw [← lof_eq_of K, LC, LinearMap.id_apply, hinv, hd]; change _ = q p f
      simp_rw [show ∀ w, t p w f.1 = if #(Φ w) = p then v (Φ w) else 0 from
        fun _ => by dsimp [t]; split_ifs <;> rfl, ite_smul, zero_smul, ← sum_filter]
      have jh w : aj B p (O K (Φ w)) ∈ Cocycle K L p := if c : #(Φ w) = p
        then hm (bW c) (ju w) else by rw [bU, dif_neg c]; exact zero_mem _
      rw [sum_congr rfl fun w m => show v (Φ w) • q #(Φ w) ⟨_, g w⟩ = q p (v (Φ w) • ⟨_, jh w⟩) by
          obtain ⟨_, e⟩ := z1.mp m; revert jh; rw [← e]; intro; exact (MS (q _) ..).symm, ← map_sum]
      symm; refine sub_eq_zero.mp <| (map_sub ..).symm.trans <| jd _ ?_
      rw [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum]
      simp_rw [SetLike.val_smul, ← map_smul]; rw [← map_sum, ← jp, ← bQ B p f.1,
        ← map_sub]; exact jc hv hDv
  have jq : inv.comp d = .id := LX fun a => funext fun w => by
    change inv (d a) w = a w; rw [hd, map_sum, Finset.sum_apply]
    simp only [MS, Pi.smul_apply, smul_eq_mul, q, LC, cohomologyOf]
    simp_rw [show ∀ p f, jm p f = cohomologyMk f from fun _ _ => rfl, hinv]
    refine (sum_eq_single w (fun _ _ h => ?_) yM).trans ?_
    · change _ * t _ w _ = 0; dsimp only [t]
      split_ifs with c <;> simp [cD, aw, O, c, hΦ.ne h.symm]
    · simp [t, cD, aw, O]
  (by
  refine ⟨LinearEquiv.ofLinearMap d inv jn jq, fun w => ⟨g w, j w⟩, ?_, fun a b => ?_⟩
  · refine (j w₁).trans <| DirectSum.of_eq_of_gradedMonoid_eq <|
      fz (by simp [hw₁] : #(Φ w₁) = 0) _ ⟨cochainOne K L, rfl⟩ <| AlternatingMap.ext fun _ => by
        have : IsEmpty (Fin #(Φ w₁)) := by rw [hw₁, card_empty]; infer_instance
        change aj B #(Φ w₁) (O K (Φ w₁)) _ = 1; rw [bU, dif_pos rfl]; exact Matrix.det_isEmpty
  · have qm {p r} (f : Cocycle K L p) (f' : Cocycle K L r) :
        q p f * q r f' = q (p + r) ⟨zM p r f.1 f'.1, bR f f'⟩ := by
      change lof K ℕ _ p (yN f) * lof K ℕ _ r (yN f') = lof K ℕ _ (p + r) (yN _)
      rw [lof_eq_of, lof_eq_of, lof_eq_of, of_mul_of]
      exact congrArg (DirectSum.of (zN K L) (p + r)) (bD p r f f')
    suffices hB : ∀ u v, d (spMul K Φ (zS K u) (zS K v)) = d (zS K u) * d (zS K v) by
      change d (spMul K Φ _ _) = d a * d b; rw [b5 a, b5 b, map_sum d, map_sum d, sum_mul,
        map_sum (spMul K Φ), LinearMap.sum_apply, map_sum d]; refine sum_congr rfl fun u _ => ?_
      rw [(spMul K Φ).map_smul, LinearMap.smul_apply, d.map_smul, map_sum (spMul K Φ _), map_sum d,
        smul_sum, mul_sum]; refine sum_congr rfl fun v _ => ?_
      rw [(spMul K Φ _).map_smul, d.map_smul, d.map_smul, d.map_smul, hB, ← mul_smul, j u, j v,
        ← (q _).map_smul, ← (q _).map_smul, qm, qm, ← (q _).map_smul]
      exact congrArg (q _) (SX (by
        change (a u * b v) • zM _ _ _ _ = zM _ _ (a u • _) (b v • _)
        rw [MS, MS, LS, ← mul_smul, mul_comm (a u)]))
    intro u v; have je : aw K #(Φ u) (O K (Φ u)) = _ := bW rfl
    have he := e6 B je (bW (S := Φ v) rfl)
    have jr : _ ∈ Cocycle K L _ := he.symm ▸ bR ⟨_, g u⟩ ⟨_, g v⟩
    rw [j u, j v, qm, show (⟨_, bR ⟨_, g u⟩ ⟨_, g v⟩⟩ : Cocycle K L _) = ⟨_, jr⟩ from SX he.symm]
    by_cases h : Disjoint (Φ u) (Φ v) ∧ ∃ w, Φ u ∪ Φ v = Φ w
    · obtain ⟨hd, w, jf⟩ := h
      have js : #(Φ w) = #(Φ u) + #(Φ v) := by rw [← jf, CU hd]
      rw [aN hΦ u v w hd jf, MS, j]
      generalize g w = hw; revert hw; rw [js]; intro hw
      exact (MS (q _) ..).symm.trans (congrArg _ (SX (by
        change _ • aj B _ _ = aj B _ _; rw [bM, if_pos hd, jf, MS])))
    · rw [b8 hΦ u v h, MZ]; refine (jd _ ?_).symm
      have h0 : Ph (spMul K id (O K (Φ u)) (O K (Φ v))) = 0 := by
        rw [bM]; split_ifs with hd
        · simp [Ph, s, show μ (Φ u ∪ Φ v) ≠ 0 from mt (jt _).mp fun ⟨w, e⟩ => h ⟨hd, w, e.symm⟩]
        · exact MZ Ph
      simpa [h0] using jc (eE je (bW (S := Φ v) rfl))
        (by simp [D, eF B _ je, ju]))
private lemma zX {K : Type u} [Field K] {M : ℕ → Type*} [∀ p, yD (M p)]
  [∀ p, Module K (M p)] {p q : ℕ} (z : M q) (c : K) : c • lof K ℕ M p
    (component K ℕ M p (lof K ℕ M q z)) = (if q = p then c else 0) • lof K ℕ M q z :=
  if h : q = p then h ▸ by rw [if_pos rfl, DirectSum.component.lof_self] else by
    rw [if_neg h, zero_smul, show component K ℕ M p (lof K ℕ M q z) = 0 by
      rw [DirectSum.component.of, dif_neg h], (lof K ℕ M p).map_zero, smul_zero]
private lemma zW {K : Type u} [Field K] {M : Type*} [LieRing M] [LieAlgebra K M] {W : Type*}
  [Finite W] [DecidableEq W] (g : W → ℕ) (ev : yH K W ≃ₗ[K] yF K M)
  (hb : ∀ w, ∃ x, ev (spBasis K w) = cohomologyOf K M (g w) x) (p : ℕ)
  (a : yH K W) : (∀ w, g w ≠ p → a w = 0) ↔ ev a ∈ cohomologyDeg K M p := by
  cases nonempty_fintype W; exact
  ⟨fun ha => by
    rw [b5 a, map_sum]; exact Submodule.sum_mem _ fun w _ =>
      if h : g w = p then let ⟨x, e⟩ := hb w; MS ev (a w) _ ▸ e ▸ MM _ _ (h ▸ ⟨x, rfl⟩)
      else by rw [ha w h, zero_smul, MZ]; exact Submodule.zero_mem _,
   fun ⟨y, hy⟩ w hn => by
    let Hq := zN K M; let f (u) := if g u = p then a u else 0; have q : ev a = ev f := by
      rw [← hy, show y = component K ℕ Hq p (ev (∑ u, a u • zS K u)) by
        rw [← b5 a, ← hy]; exact (DirectSum.component.lof_self K p y).symm, b5 f]
      simp only [f, map_sum, MS]; refine sum_congr rfl fun u _ => ?_; obtain ⟨x, e⟩ := hb u
      rw [e]; exact zX (M := Hq) x (a u)
    simpa only [f, if_neg hn] using CF (ev.injective q) w⟩
section RootAndKostant
open Finset RootPairing
section RootBasic
variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
def PosRoot (P : RootPairing ι R M N) (b : P.Base) : Type _ := {i : ι // b.IsPos i}
private abbrev yW := @PosRoot
def mkPosRoot (P : RootPairing ι R M N) (b : P.Base) (i : ι) (hi : b.IsPos i) : PosRoot P b :=
  ⟨i, hi⟩
def IsPosRootSum (P : RootPairing ι R M N) (b : P.Base) (α β γ : PosRoot P b) : Prop :=
  P.root γ.1 = P.root α.1 + P.root β.1
def IsAddBiconvex (P : RootPairing ι R M N) (b : P.Base) (S : Finset (PosRoot P b)) : Prop :=
  (∀ α β γ, IsPosRootSum P b α β γ → α ∈ S → β ∈ S → γ ∈ S) ∧
    (∀ α β γ, IsPosRootSum P b α β γ → γ ∈ S → α ∈ S ∨ β ∈ S)
omit [CharZero R] in
lemma bh (P : RootPairing ι R M N) [P.IsRootSystem] :
    Injective P.weylGroupToPerm := fun _ _ h => Subtype.ext <|
  Equiv.weightHom_injective P <| LinearEquiv.toLinearMap_injective <|
    LinearMap.ext_on_range IsRootSystem.span_root_eq_top fun i =>
      (WR P _ i).trans ((congrArg P.root (Equiv.congr_fun h i)).trans
        (WR P _ i).symm)
omit [CharZero R] in
private lemma cS (P : RootPairing ι R M N) [P.IsRootSystem] (w : P.weylGroup)
  (i : ι) : w * yG P i * w⁻¹ = yG P (yB P w i) := by
  refine bh P (EX fun k => P.root.injective ?_)
  simp only [ML, map_inv, Perm.mul_apply, MonoidHom.domRestrict_apply, Equiv.indexHom_apply,
    weylGroup.ofIdx, Equiv.reflection_indexEquiv, root_reflectionPerm, reflection_apply_root]
  set e := w.1; have a : e.weightMap (P.root (e.indexEquiv.symm k)) = P.root k := by
    rw [Hom.root_weightMap_apply, Equiv.apply_symm_apply]
  change P.root (e.indexEquiv (yA P i (e.indexEquiv.symm k))) = _
  rw [← Hom.root_weightMap_apply P P _ e.toHom, root_reflectionPerm, reflection_apply_root,
    map_sub, MS, a, Hom.root_weightMap_apply P P i e.toHom,
    show P.pairing (e.indexEquiv.symm k) i = P.pairing k (e.indexEquiv i) by
      change P.toLinearMap _ (P.coroot i) = P.toLinearMap (P.root k) _
      rw [show P.coroot i = e.coweightMap (P.coroot (e.indexEquiv i)) by
        rw [Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]]
      simpa [a] using (LinearMap.congr_fun (Hom.weight_coweight_transpose_apply P P
        (P.coroot (e.indexEquiv i)) e.toHom) (P.root (e.indexEquiv.symm k))).symm]
omit [CharZero R] in
private lemma dT (P : RootPairing ι R M N) [P.IsRootSystem]
  (i : ι) : yG P (yA P i i) = yG P i :=
  bh P <| EX fun k => P.root.injective <| by
    change P.root (yA P _ k) = P.root (yA P i k)
    rw [RP P, RP P, P.reflection_apply, P.reflection_apply,
      RP P, RS P, show P.coroot' (yA P i i) = -P.coroot' i from LX fun x => by
        change P.toLinearMap x (P.coroot _) = _
        rw [P.coroot_reflectionPerm, P.coreflection_apply_self, map_neg]; rfl]; simp [smul_neg]
private lemma d8 [Finite ι] [IsDomain R] (P : RootPairing ι R M N)
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) :
  Subgroup.closure (yG P '' (b.support : Set ι)) = ⊤ := by
  set G := Subgroup.closure ((fun j => yG P j) '' (b.support : Set ι))
  have c : ∀ i, yG P i ∈ G := fun i => b.induction_reflect i
    (fun _ h => by rwa [dT])
    (fun _ h => Subgroup.subset_closure (Set.mem_image_of_mem _ h))
    fun k j d e => by
      have a : yG P j ∈ G := Subgroup.subset_closure (Set.mem_image_of_mem _ e)
      change yG P ((yB P) (yG P j) k) ∈ G
      rw [← cS P (weylGroup.ofIdx P j) k]; exact G.mul_mem (G.mul_mem a d) (G.inv_mem a)
  rw [eq_top_iff]; rintro ⟨_, f⟩ _
  exact weylGroup.induction P c G.one_mem (fun _ _ _ _ => G.mul_mem) f
omit [CharZero R] in
private lemma cV (P : RootPairing ι R M N) (i : ι) :
  yG P i * yG P i = 1 := SX <| by
  change Equiv.reflection P i * Equiv.reflection P i = 1
  conv_lhs => arg 1; rw [← Equiv.reflection_inv P i]
  exact inv_mul_cancel _
private lemma aa {P : RootPairing ι R M N} (b : P.Base) {i : ι}
  (hi : b.IsPos i) : ¬ b.IsPos (yA P i i) := by
  have : b.height (yA P i i) = -b.height i := b.height_reflectionPerm_self i
  have : 0 < b.height i := hi; change ¬ 0 < b.height _; omega
private lemma bX {P : RootPairing ι R M N} (b : P.Base) {k : ι}
  (a : ¬ b.IsPos k) : b.IsPos (yA P k k) := by
  have : b.height (yA P k k) = -b.height k := b.height_reflectionPerm_self k
  have := b.height_ne_zero k; have : ¬ 0 < b.height k := a; change 0 < b.height _; omega
private lemma cR [Finite ι] [IsDomain R] {P : RootPairing ι R M N}
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {j k : ι} (d : j ∈ b.support)
  (e : ¬ b.IsPos k) (c : b.IsPos (yA P j k)) : k = yA P j j := by
  by_cases h : yA P k k = j
  · exact P.root.injective (by
      rw [← h, RP P, RS P, RP P, RS P, neg_neg])
  have : 0 < b.height (yA P j (yA P k k)) := (bX b e).reflectionPerm d h
  have a : yA P j (yA P k k) = (yA P) (yA P j k) (yA P j k) := P.root.injective (by
    rw [RP P, RP P, RS P, map_neg, RP P, RS P, RP P])
  have : b.height (yA P j (yA P k k)) = -b.height (yA P j k) := a ▸ b.height_reflectionPerm_self _
  have : 0 < b.height (yA P j k) := c; omega
private lemma b7 {ι R M N : Type*} [Finite ι] [CommRing R]
  [CharZero R] [IsDomain R] [yD M] [Module R M] [yD N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) {S : Finset (yW P b)}
  (r : IsAddBiconvex P b S) (q : S.Nonempty) : ∃ α ∈ S, α.1 ∈ b.support := by
  obtain ⟨α, hα, g⟩ := S.exists_min_image (fun β => b.height β.1) q
  refine ⟨α, hα, not_not.1 fun p => ?_⟩
  obtain ⟨j, c, f⟩ := α.2.exists_mem_support_pos_pairingIn; rw [P.zero_lt_pairingIn_iff'] at f
  obtain ⟨k, d⟩ := P.root_sub_root_mem_of_pairingIn_pos f fun e => p (e ▸ c)
  have a : b.IsPos k := α.2.sub c d
  have := (b.height_sub d).trans (by rw [Base.height_one_of_mem_support c])
  have := Base.height_one_of_mem_support c; have : 0 < b.height k := a
  rcases r.2 ⟨j, b.isPos_of_mem_support c⟩ ⟨k, a⟩ α (by change _ = _; rw [d]; abel) hα
    with h | h <;> { have := g _ h; dsimp at this; omega }
end RootBasic
section RootFin
variable {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
noncomputable instance instFintypePosRoot (P : RootPairing ι R M N) (b : P.Base) :
    Fintype (PosRoot P b) :=
  @Subtype.fintype ι b.IsPos (fun _ => Classical.propDecidable _) inferInstance
noncomputable def weylInvSet (P : RootPairing ι R M N) (b : P.Base) (w : P.weylGroup) :
    Finset (PosRoot P b) :=
  @Finset.filter (PosRoot P b) (fun α => ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α.1))
    (fun _ => Classical.propDecidable _) univ
private lemma av (P : RootPairing ι R M N) (b : P.Base) (w : P.weylGroup)
  (α : yW P b) : α ∈ weylInvSet P b w ↔ ¬ b.IsPos (yB P w⁻¹ α.1) :=
  (@Finset.mem_filter (yW P b) _ (fun _ => Classical.propDecidable _) univ α).trans
    (and_iff_right (MU α))
omit [CharZero R] in
noncomputable instance instFintypeWeylGroup (P : RootPairing ι R M N) [P.IsRootSystem] :
    Fintype P.weylGroup :=
  let _ := Classical.typeDecidableEq ι
  Fintype.ofInjective P.weylGroupToPerm (bh P)
private lemma aA (P : RootPairing ι R M N) (b : P.Base) (w : P.weylGroup) :
  IsAddBiconvex P b (weylInvSet P b w) := by
  have a : ∀ α β γ, IsPosRootSum P b α β γ → b.height (yB P w⁻¹ γ.1) =
      b.height (yB P w⁻¹ α.1) + b.height (yB P w⁻¹ β.1) := fun _ _ _ h =>
    b.height_add (by rw [← WR P, ← WR P, ← WR P, ← smul_add, ← h])
  refine ⟨fun α β γ h hα hβ => ?_, fun α β γ h hγ => ?_⟩
  · rw [av] at hα hβ ⊢; have := a α β γ h; change ¬ 0 < b.height _ at hα hβ ⊢; omega
  · rw [av] at hγ; simp only [av]; have := a α β γ h
    by_contra hn; rw [not_or, not_not, not_not] at hn
    change ¬ 0 < b.height _ at hγ; change 0 < b.height _ ∧ 0 < b.height _ at hn; omega
private lemma aV {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
  [IsDomain R] [yD M] [Module R M] [yD N] [Module R N]
  (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) (w : P.weylGroup) : weylInvSet P b w = ∅ ↔ w = 1 := by
  classical
  refine ⟨fun h => ?_, fun h => h ▸ eq_empty_of_forall_notMem fun α hα =>
    (av P b 1 α).1 hα (by simpa using α.2)⟩
  have jf : ∀ i, b.IsPos i → b.IsPos (yB P w i) := fun i hi => by
    let S := univ.filter b.IsPos
    have he : S.image (yB P w⁻¹) = S := eq_of_subset_of_card_le (fun _ hx => by
      obtain ⟨j, y, rfl⟩ := z3.1 hx; exact z1.2 ⟨MU _, not_not.1 fun hn =>
        notMem_empty _ (h ▸ (av P b w ⟨j, (z1.1 y).2⟩).2 hn)⟩)
      (CI _ (yB P w⁻¹).injective).ge
    have jh : i ∈ S := z1.2 ⟨MU i, hi⟩; rw [← he] at jh
    obtain ⟨k, hk, jt⟩ := z3.1 jh; have : yB P w i = k := by
      rw [← jt, ← Perm.mul_apply, ← ML, mul_inv_cancel, map_one]; rfl
    exact this ▸ (z1.1 hk).2
  let s : ι → P.weylGroup := yG P; let c (t : List ι) := (t.map s).prod
  have jq : ∀ a, (s a)⁻¹ = s a := fun a => (eq_inv_of_mul_eq_one_left (cV P a)).symm
  have jc : ∃ n, ∃ l : List ι, l.length = n ∧ (∀ j ∈ l, j ∈ b.support) ∧ c l = w := by
    obtain ⟨l, hl, hp⟩ := Subgroup.closure_induction
      (p := fun u _ => ∃ l, (∀ j ∈ l, j ∈ b.support) ∧ c l = u)
      (fun _ h => by obtain ⟨j, y, rfl⟩ := h; exact ⟨[j], by simpa using y, by simp [c]⟩)
      ⟨[], by simp, rfl⟩
      (fun _ _ _ _ ⟨l₁, h₁, p₁⟩ ⟨l₂, h₂, p₂⟩ =>
        ⟨l₁ ++ l₂, fun j y => (List.mem_append.1 y).elim (h₁ j) (h₂ j), by simp [c, p₁, p₂]⟩)
      (fun _ _ ⟨l, hl, hp⟩ => ⟨l.reverse, fun j y => hl j (List.mem_reverse.1 y), by
        have hr : ∀ r : List ι, c r.reverse = (c r)⁻¹ := fun r => by
          induction r with
          | nil => simp [c]
          | cons a t ih =>
            have h1 : c (a :: t).reverse = c t.reverse * s a := by simp [c]
            rw [h1, ih, ← jq a]; exact (mul_inv_rev (s a) (c t)).symm
        exact hp ▸ hr l⟩)
      (show w ∈ Subgroup.closure (s '' (b.support : Set ι)) by
        rw [d8 P b]; trivial)
    exact ⟨l.length, l, rfl, hl, hp⟩
  obtain ⟨l, z, jp, je⟩ := Nat.find_spec jc; cases hn : Nat.find jc with
  | zero => rw [← je, List.eq_nil_of_length_eq_zero (z.trans hn)]; rfl
  | succ m =>
    have jd : l ≠ [] := fun e => by simp [e, hn] at z
    set d := l.getLast jd; set f := l.dropLast
    have g : l = f ++ [d] := (List.dropLast_append_getLast jd).symm
    have jj : d ∈ b.support := jp d (List.getLast_mem jd)
    have jm : ∀ j ∈ f, j ∈ b.support := fun j y => jp j (g ▸ List.mem_append_left _ y)
    have jr : ∀ t : List ι, b.IsPos ((yB P) (c t * s d) d) → ∃ t₁ j t₂,
        t = t₁ ++ j :: t₂ ∧ ¬ b.IsPos ((yB P) (c t₂ * s d) d) ∧
        b.IsPos ((yB P) (s j * (c t₂ * s d)) d) := fun t => by
      induction t with
      | nil => intro hp; simp only [c, List.map_nil, List.prod_nil, M3] at hp
               exact (aa b (b.isPos_of_mem_support jj) hp).elim
      | cons a r ih => exact fun hp => if hr : b.IsPos ((yB P) (c r * s d) d) then
          let ⟨t₁, j, t₂, e, h1, h2⟩ := ih hr; ⟨a :: t₁, j, t₂, by simp [e], h1, h2⟩
        else ⟨[], a, r, rfl, hr, by simpa [c, mul_assoc] using hp⟩
    obtain ⟨t₁, j, t₂, q, h1, h2⟩ := jr f (by
      rw [show c f * s d = w by rw [← je, g]; simp [c]]
      exact jf d (b.isPos_of_mem_support jj))
    have jn := cR b (jm j (by simp [q])) h1 h2
    have jg : (yB P) (c t₂) d = j := P.root.injective <| neg_injective <| by
      have hr := WR P (c t₂) (yA P d d); change (yB P) (c t₂) (yA P d d) = _ at jn
      rwa [jn, RP P, RP P, RS P, RS P, smul_neg, WR P] at hr
    have js : s j * (c t₂ * s d) = c t₂ := by
      rw [← MA]; dsimp [s]; rw [← jg, ← cS]; simp [mul_assoc, cV]
    exact (Nat.find_min jc (m := (t₁ ++ t₂).length)
      (by have : l.length = t₁.length + t₂.length + 2 := by rw [g, q]; simp; omega
          rw [List.length_append]; omega)
      ⟨t₁ ++ t₂, rfl, fun x hx => jm x (q ▸ (List.mem_append.1 hx).elim
        (List.mem_append_left _) (List.mem_append_right _ ∘ List.mem_cons_of_mem j)), by
        rw [← je, g, q]; simp only [c, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, List.map_nil, List.prod_nil, M2, MA, js]⟩).elim
lemma aC {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) :
    Injective (weylInvSet P b) := fun u v huv =>
  inv_mul_eq_one.1 <| (aV P b _).1 <| ext fun α => by
    simp only [av, notMem_empty, iff_false, not_not, mul_inv_rev, inv_inv, map_mul,
      Perm.mul_apply]; set γ := P.weylGroupToPerm u α.1
    by_cases hγ : b.IsPos γ
    · have : mkPosRoot P b γ hγ ∉ weylInvSet P b u := by
        rw [av, not_not]; change b.IsPos (P.weylGroupToPerm (u⁻¹ * u) α.1); simpa using α.2
      rwa [huv, av, not_not] at this
    set γ' := P.reflectionPerm γ γ
    have a : ∀ w, P.root (P.weylGroupToPerm w γ') = -P.root (P.weylGroupToPerm w γ) := fun w => by
      rw [← WR P, RP P, RS P, smul_neg, WR P]
    have c : mkPosRoot P b γ' (bX b hγ) ∈ weylInvSet P b u := by
      rw [av]; change ¬ b.IsPos (P.weylGroupToPerm u⁻¹ γ')
      rw [show P.weylGroupToPerm u⁻¹ γ' = P.reflectionPerm α.1 α.1 from P.root.injective (by
        rw [a, RP P, RS P, neg_inj]; change P.root (P.weylGroupToPerm (u⁻¹ * u) α.1) = _; simp)]
      exact aa b α.2
    rw [huv, av] at c
    have d : P.weylGroupToPerm v⁻¹ γ' = P.reflectionPerm (P.weylGroupToPerm v⁻¹ γ)
        (P.weylGroupToPerm v⁻¹ γ) :=
      P.root.injective (by rw [a, RP P, RS P])
    exact not_not.1 fun h => c (d.symm ▸ bX b h)

theorem isAddBiconvex_iff_existsUnique_weylInvSet {ι R M N : Type*} [Fintype ι] [CommRing R]
    [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (S : Finset (PosRoot P b)) :
    IsAddBiconvex P b S ↔ ∃! w : P.weylGroup, weylInvSet P b w = S := by
  classical
  refine ⟨fun hS => ?_, fun ⟨w, hw, _⟩ => hw ▸ aA P b w⟩
  suffices H : ∀ n (T : Finset (PosRoot P b)), T.card = n → IsAddBiconvex P b T →
      ∃ w, weylInvSet P b w = T from
    let ⟨w, hw⟩ := H _ S rfl hS; ⟨w, hw, fun _ h => aC P b (h.trans hw.symm)⟩
  intro n; induction n with
  | zero => exact fun T hT _ =>
      ⟨1, by rw [card_eq_zero.1 hT, (aV P b 1).2 rfl]⟩
  | succ m ih =>
    intro T hT p; obtain ⟨α, hαT, hj⟩ := b7 P b p (card_pos.1 (by omega))
    let j (β : PosRoot P b) (h : β ≠ α) : PosRoot P b :=
      ⟨P.reflectionPerm α.1 β.1, β.2.reflectionPerm hj fun e => h (SX e)⟩
    have jd : ∀ β h h', j (j β h) h' = β := fun β _ _ => SX (PS P _ _)
    have k : ∀ β h, j β h ≠ α := fun β h e => aa b α.2 <| by
      have : P.reflectionPerm α.1 (j β h).1 = P.reflectionPerm α.1 α.1 :=
        congrArg (fun z : PosRoot P b => P.reflectionPerm α.1 z.1) e
      rw [PS P] at this; exact this ▸ β.2
    let T' := (T.erase α).attach.image fun x => j x.1 (z4.1 x.2).1
    have hαn : α ∉ T' := fun hm => let ⟨x, _, e⟩ := z3.1 hm; k x.1 (z4.1 x.2).1 e
    have f : ∀ β h, β ∈ T' ↔ j β h ∈ T := fun β h => ⟨fun hm => by
      obtain ⟨x, _, hx⟩ := z3.1 hm; exact (SX (by dsimp [j]; rw [← congrArg Subtype.val hx, PS P]) :
        x.1 = j β h) ▸ mem_of_mem_erase x.2,
      fun hm => z3.2 ⟨⟨j β h, z4.2 ⟨k β h, hm⟩⟩, mem_attach _ _, jd β h (k β h)⟩⟩
    have je : T'.card = m := by
      have hi : Injective fun x : {x // x ∈ T.erase α} => j x.1 (z4.1 x.2).1 :=
        fun x y h => SX <| SX <| by
          have e := congrArg (fun z : PosRoot P b => P.reflectionPerm α.1 z.1) h
          dsimp only [j] at e; rwa [PS P, PS P] at e
      rw [CI _ hi, card_attach, CE hαT, hT]; rfl
    have q : ∀ {a c d} (ha hc hd), IsPosRootSum P b a c d →
        IsPosRootSum P b (j a ha) (j c hc) (j d hd) := fun {a c d} _ _ _ h => by
      change P.root (P.reflectionPerm α.1 d.1) =
        P.root (P.reflectionPerm α.1 a.1) + P.root (P.reflectionPerm α.1 c.1)
      rw [RP P, RP P, RP P, ← MD, h]
    have r : ∀ {x d} (hx : x ≠ α) (hd : d ≠ α), P.root d.1 = P.root α.1 + P.root x.1 →
        j d hd ∈ T → j x hx ∈ T := fun {x d} hx hd hh hdT => p.1 α (j d hd) (j x hx) (by
      change P.root (P.reflectionPerm α.1 x.1) = _ + P.root (P.reflectionPerm α.1 d.1)
      rw [RP P α.1 d.1, hh, MD, RS P, ← RP P]; abel) hαT hdT
    obtain ⟨v, hv⟩ := ih T' je ⟨fun a c d h ha hc => by
      have s : a ≠ α := fun e => hαn (e ▸ ha); have t : c ≠ α := fun e => hαn (e ▸ hc)
      have g : d ≠ α := fun e => by
        have := b.height_add h; have : 0 < b.height a.1 := a.2; have : 0 < b.height c.1 := c.2
        have := e ▸ Base.height_one_of_mem_support hj; omega
      exact (f d g).2 (p.1 _ _ _ (q s t g h) ((f a s).1 ha) ((f c t).1 hc)),
      fun a c d h hd => by
        have g : d ≠ α := fun e => hαn (e ▸ hd)
        by_cases ha : a = α
        · have hc : c ≠ α := fun ec => (two_ne_zero : (2 : R) ≠ 0) ((LinearIndependent.pair_iff.1
            (IsReduced.linearIndependent P (fun e => g (SX e)) fun e =>
              aa b α.2 ((P.root.injective (by
                simp [RS P, e.symm]) : d.1 = P.reflectionPerm α.1 α.1) ▸ d.2)))
            (-1) 2 (by change P.root d.1 = _ at h; rw [ha, ec, ← two_smul R] at h; simp [h])).2
          exact inr ((f c hc).2 (r hc g (ha ▸ h) ((f d g).1 hd)))
        by_cases hc : c = α
        · exact inl ((f a ha).2 (r ha g (add_comm (P.root a.1) _ ▸ hc ▸ h) ((f d g).1 hd)))
        exact (p.2 _ _ _ (q ha hc g h) ((f d g).1 hd)).imp (f a ha).2 (f c hc).2⟩
    let sj := weylGroup.ofIdx P α.1
    have jc : sj⁻¹ = sj := (eq_inv_of_mul_eq_one_left (cV P α.1)).symm
    refine ⟨sj * v, ext fun β => ?_⟩
    by_cases hβ : β = α
    · subst hβ; simp only [hαT, iff_true, av, mul_inv_rev, jc, ML, Perm.mul_apply]
      have hr : P.weylGroupToPerm v⁻¹ (P.weylGroupToPerm sj β.1) =
          P.reflectionPerm (P.weylGroupToPerm v⁻¹ β.1) (P.weylGroupToPerm v⁻¹ β.1) :=
        P.root.injective (by
          change P.root (P.weylGroupToPerm v⁻¹ (P.reflectionPerm β.1 β.1)) = _
          rw [← WR P, RP P, RS P, smul_neg, WR P, RP P, RS P])
      rw [hr]; exact aa b
        (not_not.1 fun hn => (hv.symm ▸ hαn) ((av P b v β).2 hn))
    have h1 := f (j β hβ) (k β hβ)
    rw [show j (j β hβ) (k β hβ) = β from SX (PS P α.1 β.1), ← hv] at h1
    rw [← h1, av, av, mul_inv_rev, jc, ML, Perm.mul_apply]; rfl
private abbrev zA := @isAddBiconvex_iff_existsUnique_weylInvSet
lemma dS [IsDomain R] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) [DecidableEq (PosRoot P b)]
    (u v z : P.weylGroup) (t : Disjoint (weylInvSet P b u) (weylInvSet P b v))
    (d2 : Disjoint (weylInvSet P b v) (weylInvSet P b z))
    (s : Disjoint (weylInvSet P b u) (weylInvSet P b z)) (w : P.weylGroup)
    (hw : weylInvSet P b u ∪ weylInvSet P b v ∪ weylInvSet P b z = weylInvSet P b w) :
    (∃ uv, weylInvSet P b u ∪ weylInvSet P b v = weylInvSet P b uv) ↔
      (∃ vz, weylInvSet P b v ∪ weylInvSet P b z = weylInvSet P b vz) := by
  have f : ∀ {X Y Z}, IsAddBiconvex P b X → IsAddBiconvex P b Y → IsAddBiconvex P b Z →
      Disjoint Z (X ∪ Y) → X ∪ Y ∪ Z = weylInvSet P b w → ∃ x, X ∪ Y = weylInvSet P b x :=
    fun {X Y Z} hX hY hZ dZ hu =>
      let ⟨x, q, _⟩ := (zA P b (X ∪ Y)).1
        ⟨fun a c d h k p => (z2.1 (hu.symm ▸ (aA P b w).1 a c d h
          (hu ▸ mem_union_left Z k) (hu ▸ mem_union_left Z p))).resolve_right fun e =>
          (hZ.2 a c d h e).elim (DL.1 dZ · k) (DL.1 dZ · p),
         fun a c d h r => (z2.1 r).elim
          (fun x => (hX.2 a c d h x).imp (mem_union_left Y) (mem_union_left Y))
          (fun y => (hY.2 a c d h y).imp (mem_union_right X) (mem_union_right X))⟩; ⟨x, q.symm⟩
  have hu := aA P b u; have g := aA P b v; have j := aA P b z
  exact ⟨fun _ => f g j hu (disjoint_union_right.2 ⟨t, s⟩)
      (by rw [← hw]; ext; simp [or_left_comm, or_comm]),
    fun _ => f hu g j (disjoint_union_right.2 ⟨s.symm, d2.symm⟩) hw⟩
end RootFin
def InversionAlgebra (K : Type u) [Field K] {ι R M N : Type*} [Fintype ι] [CommRing R]
    [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] (b : P.Base) [LinearOrder (PosRoot P b)] :
    Type _ := P.weylGroup → K
private abbrev zC := @InversionAlgebra
section InversionAlgebraInstances
variable {K : Type u} [Field K] {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
  [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} [ord : LinearOrder (PosRoot P b)]
instance instAddCommGroupInversionAlgebra : AddCommGroup (InversionAlgebra K P b) := Pi.addCommGroup
instance instModuleInversionAlgebra : Module K (InversionAlgebra K P b) :=
  Pi.module P.weylGroup (fun _ => K) K
noncomputable def invBasis (K : Type u) [Field K] (P : RootPairing ι R M N) [P.IsRootSystem]
    (b : P.Base) [LinearOrder (PosRoot P b)] (w : P.weylGroup) : InversionAlgebra K P b :=
  @spBasis K _ P.weylGroup (Classical.typeDecidableEq _) w
omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
private lemma ce [DecidableEq P.weylGroup] (w : P.weylGroup) :
  invBasis K P b w = spBasis K w := funext fun _ => by
  simp only [invBasis, spBasis]; split_ifs <;> rfl
lemma fq (a : InversionAlgebra K P b) : spMul K (weylInvSet P b) (invBasis K P b 1) a = a := by
  classical
  have c := (aV P b 1).2 rfl; rw [ce, b5 a, map_sum]; refine sum_congr rfl fun w _ => ?_
  rw [MS, aN (aC P b) 1 w w (by simp [c]) (by simp [c])]; simp [c, shuffleSign, shuffleInv]
lemma fa (a : InversionAlgebra K P b) : spMul K (weylInvSet P b) a (invBasis K P b 1) = a := by
  classical
  have c := (aV P b 1).2 rfl; rw [ce, b5 a, map_sum, LU]; refine sum_congr rfl fun w _ => ?_
  rw [MS, LS, aN (aC P b) w 1 w (by simp [c]) (by simp [c])]; simp [c, shuffleSign, shuffleInv]
noncomputable instance instRingInversionAlgebra : Ring (InversionAlgebra K P b) :=
  { (inferInstance : AddCommGroup (InversionAlgebra K P b)) with
    mul x y := spMul K (weylInvSet P b) x y, one := invBasis K P b 1
    one_mul := fq, mul_one := fa
    mul_assoc := d4 (aC P b) (dS P b)
    zero_mul x := LinearMap.congr_fun (map_zero (spMul K (weylInvSet P b))) x
    mul_zero x := map_zero (spMul K (weylInvSet P b) x)
    left_distrib x y z := map_add (spMul K (weylInvSet P b) x) y z
    right_distrib x y z := LinearMap.congr_fun (map_add (spMul K (weylInvSet P b)) x y) z }
noncomputable instance instAlgebraInversionAlgebra : Algebra K (InversionAlgebra K P b) :=
  Algebra.ofModule (fun r x y => LinearMap.congr_fun (map_smul (spMul K (weylInvSet P b)) r x) y)
    fun r x y => map_smul (spMul K (weylInvSet P b) x) r y
noncomputable def inversionDeg (K : Type u) [Field K] (P : RootPairing ι R M N) [P.IsRootSystem]
    (b : P.Base) [LinearOrder (PosRoot P b)] (p : ℕ) : Submodule K (InversionAlgebra K P b) where
  carrier := {a | ∀ w : P.weylGroup, (weylInvSet P b w).card ≠ p → a w = 0}
  add_mem' ha hb w hw := (congrArg₂ (· + ·) (ha w hw) (hb w hw)).trans (add_zero 0)
  zero_mem' _ _ := rfl
  smul_mem' c _ ha w hw := (congrArg (c * ·) (ha w hw)).trans (mul_zero c)

theorem invBasis_mul_eq (u v w : P.weylGroup) (hd : Disjoint (weylInvSet P b u) (weylInvSet P b v))
    (hun : weylInvSet P b u ∪ weylInvSet P b v = weylInvSet P b w) :
    invBasis K P b u * invBasis K P b v =
      (shuffleSign (weylInvSet P b u) (weylInvSet P b v) : K) • invBasis K P b w := by
  classical
  change spMul K (weylInvSet P b) _ _ = _; simp only [ce]; exact aN (aC P b) u v w hd hun

theorem invBasis_mul_eq_zero (u v : P.weylGroup)
    (h : ¬ (Disjoint (weylInvSet P b u) (weylInvSet P b v) ∧
      ∃ w : P.weylGroup, weylInvSet P b u ∪ weylInvSet P b v = weylInvSet P b w)) :
    invBasis K P b u * invBasis K P b v = 0 := by
  classical
  change spMul K (weylInvSet P b) _ _ = 0; simp only [ce]; exact b8 (aC P b) u v h
noncomputable def invBasisFamily (K : Type u) [Field K] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) [LinearOrder (PosRoot P b)] :
    Basis P.weylGroup K (InversionAlgebra K P b) :=
  Basis.ofEquivFun (LinearEquiv.refl K (P.weylGroup → K))
omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
private lemma gz (w : P.weylGroup) : invBasis K P b w w = 1 := by
  simp [invBasis, spBasis]
omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
private lemma b9 {w u : P.weylGroup} (h : u ≠ w) : invBasis K P b w u = 0 := by
  simp [invBasis, spBasis, h]
end InversionAlgebraInstances
section SemisimpleKostant
open LieAlgebra LieModule IsKilling RootPairing
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
omit [CharZero K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  [LieModule.IsTriangularizable K H L] in
private lemma aX {α β : H → K} {x y : L} (hx : x ∈ rootSpace H α)
  (hy : y ∈ rootSpace H β) : ⁅x, y⁆ ∈ rootSpace H (α + β) :=
  mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L α β hx hy
noncomputable def maxNilpotentSubmodule (b : (rootSystem H).Base) : Submodule K L :=
  ⨆ α : PosRoot (rootSystem H) b, (rootSpace H α.1.1).toSubmodule
private lemma c7 (b : (rootSystem H).Base) (α β : yW (rootSystem H) b)
  (hb : rootSpace H (α.1.1 + β.1.1) ≠ ⊥) : ∃ γ : yW (rootSystem H) b,
  γ.1.1 = ⟨α.1.1 + β.1.1, hb⟩ ∧
    (rootSystem H).root γ.1 = (rootSystem H).root α.1 + (rootSystem H).root β.1 :=
  let P := rootSystem H; let γr : H.root := ⟨⟨α.1.1 + β.1.1, hb⟩, z1.2 ⟨MU _, fun c =>
    aa b α.2 ((P.root.injective (by
      rw [RP P, RS P]; exact LX fun t => eq_neg_of_add_eq_zero_right (CF c t)) : β.1 = _) ▸ β.2)⟩⟩
  have a : P.root γr = P.root α.1 + P.root β.1 := LX fun _ => rfl
  ⟨⟨γr, α.2.add β.2 a⟩, rfl, a⟩
lemma dY (b : (rootSystem H).Base) {x y : L} (hx : x ∈ maxNilpotentSubmodule H b)
    (hy : y ∈ maxNilpotentSubmodule H b) : ⁅x, y⁆ ∈ maxNilpotentSubmodule H b :=
  (show maxNilpotentSubmodule H b ≤ (maxNilpotentSubmodule H b).comap ((toEnd K L L).flip y) from
    iSup_le fun α u hxα => (show maxNilpotentSubmodule H b ≤
      (maxNilpotentSubmodule H b).comap (toEnd K L L u) from iSup_le fun β v hyβ => by
      have hm := aX H hxα hyβ; by_cases hb : rootSpace H (α.1.1 + β.1.1) = ⊥
      · change ⁅u, v⁆ ∈ rootSpace H _ at hm; rw [hb, LieSubmodule.mem_bot] at hm
        change ⁅u, v⁆ ∈ maxNilpotentSubmodule H b; rw [hm]; exact zero_mem _
      · obtain ⟨γ, hγ, _⟩ := c7 H b α β hb; exact Submodule.mem_iSup_of_mem γ (hγ.symm ▸ hm)) hy) hx
noncomputable def maxNilpotent (b : (rootSystem H).Base) : LieSubalgebra K L :=
  { maxNilpotentSubmodule H b with lie_mem' := dY H b }
theorem maxNilpotent_isNilpotent (b : (rootSystem H).Base) :
    LieRing.IsNilpotent (maxNilpotent H b) := by
  let P := rootSystem H; let d (k : ℕ) : Submodule K L :=
    ⨆ (α : PosRoot P b) (_ : (k : ℤ) ≤ b.height α.1), (rootSpace H α.1.1).toSubmodule
  have e : ∀ k {x y}, x ∈ maxNilpotentSubmodule H b → y ∈ d k → ⁅x, y⁆ ∈ d (k + 1) :=
    fun k {x y} hx hy => (show maxNilpotentSubmodule H b ≤
        (d (k + 1)).comap ((toEnd K L L).flip y) from iSup_le fun α u hα =>
      (show d k ≤ (d (k + 1)).comap (toEnd K L L u) from
        iSup_le fun β => iSup_le fun _ v hβ => by
          have g := aX H hα hβ; by_cases p : rootSpace H (α.1.1 + β.1.1) = ⊥
          · change ⁅u, v⁆ ∈ rootSpace H _ at g; rw [p, LieSubmodule.mem_bot] at g
            change ⁅u, v⁆ ∈ d (k + 1); rw [g]; exact zero_mem _
          obtain ⟨γ, hγ, s⟩ := c7 H b α β p
          exact Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem
            (by have : 0 < b.height α.1 := α.2; have := b.height_add s; push_cast; omega)
            (hγ.symm ▸ g))) hy) hx
  have q : ∀ k (z : maxNilpotent H b),
      z ∈ lowerCentralSeries K (maxNilpotent H b) (maxNilpotent H b) k → z.1 ∈ d (k + 1) := by
    intro k; induction k with
    | zero => exact fun z _ => (show maxNilpotentSubmodule H b ≤ d 1 from iSup_le fun α =>
        le_iSup_of_le α (le_iSup_of_le (show (1 : ℤ) ≤ b.height α.1 from α.2) le_rfl)) z.2
    | succ k ih =>
      let Ik : LieIdeal K (maxNilpotent H b) :=
        { carrier := {z | z.1 ∈ d (k + 2)}, add_mem' := fun a c => (d (k + 2)).add_mem a c
          zero_mem' := (d (k + 2)).zero_mem, smul_mem' := fun c _ h => (d (k + 2)).smul_mem c h
          lie_mem := fun {x _} hy => (show d (k + 3) ≤ d (k + 2) from iSup_le fun α =>
            iSup_le fun hα => le_iSup_of_le α (le_iSup_of_le
              (show ((k + 2 : ℕ) : ℤ) ≤ b.height α.1 by push_cast at hα ⊢; omega) le_rfl))
            (e (k + 2) x.2 hy) }
      intro z j; rw [lowerCentralSeries_succ] at j; exact (LieSubmodule.lieSpan_le (N := Ik)).2
        (by rintro _ ⟨⟨x, _⟩, ⟨y, hy⟩, rfl⟩; exact e (k + 1) x.2 (ih y hy)) j
  let M := (univ : Finset (PosRoot P b)).sup fun α => (b.height α.1).natAbs
  refine (LieModule.isNilpotent_iff K _ _).2 ⟨M, (LieSubmodule.eq_bot_iff _).2 fun z j => SX ?_⟩
  have r := q M z j; rwa [show d (M + 1) = ⊥ by
    simp only [d, iSup_eq_bot]; intro α _; exfalso
    have := le_sup (f := fun β : PosRoot P b => (b.height β.1).natAbs) (MU α)
    have : 0 < b.height α.1 := α.2; omega] at r
private lemma dz (b : (rootSystem H).Base) :
  ∃ e f : yW (rootSystem H) b → L, (∀ α, e α ∈ rootSpace H α.1.1 ∧ e α ≠ 0) ∧
    (∀ α, f α ∈ rootSpace H (-α.1.1) ∧ f α ≠ 0) ∧ ∀ α, yI K L (e α) (f α) = 1 :=
  have a : ∀ α : yW (rootSystem H) b, ∃ x y : L, (x ∈ rootSpace H α.1.1 ∧ x ≠ 0) ∧
      (y ∈ rootSpace H (-α.1.1) ∧ y ≠ 0) ∧ yI K L x y = 1 := fun α => by
    obtain ⟨x, a, c⟩ := α.1.1.exists_ne_zero
    obtain ⟨y, d, j⟩ : ∃ y ∈ rootSpace H (-α.1.1), yI K L x y ≠ 0 := by
      by_contra h; have k := mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H a
        fun y d => not_not.1 fun k => h ⟨y, d, k⟩
      rw [ker_killingForm_eq_bot] at k; exact c k
    have g : killingForm K L x ((killingForm K L x y)⁻¹ • y) = 1 := by simp [inv_mul_cancel₀ j]
    exact ⟨x, _, ⟨a, c⟩, ⟨MM _ _ d, fun z => by simp [z] at g⟩, g⟩
  ⟨fun α => (a α).choose, fun α => (a α).choose_spec.choose,
    fun α => (a α).choose_spec.choose_spec.1, fun α => (a α).choose_spec.choose_spec.2.1,
    fun α => (a α).choose_spec.choose_spec.2.2⟩
private lemma aW {α β : H → K} {x y : L} (hx : x ∈ rootSpace H α)
  (hy : y ∈ rootSpace H β) (hs : α + β ≠ 0) : yI K L x y = 0 :=
  have ⟨t, c⟩ := not_forall.1 (hs ∘ funext)
  have h : yI K L ⁅(t : L), x⁆ y + yI K L x ⁅(t : L), y⁆ = 0 := by
    change traceForm K L L ⁅(t : L), x⁆ y + traceForm K L L x ⁅(t : L), y⁆ = 0
    rw [traceForm_apply_lie_apply', neg_add_cancel]
  have a : ⁅(t : L), x⁆ = α t • x := lie_eq_smul_of_mem_rootSpace hx t
  have b : ⁅(t : L), y⁆ = β t • y := lie_eq_smul_of_mem_rootSpace hy t
  (by
  rw [a, b] at h; simp only [MS, LS, smul_eq_mul, ← add_mul] at h
  exact (mul_eq_zero.1 h).resolve_left c)
private lemma cY {α : Weight K H L} (hα : α.IsNonZero) {u v x : L}
  (hu : u ∈ rootSpace H α) (b : u ≠ 0) (d : yI K L u v = 1)
  (hx : x ∈ rootSpace H α) : x = yI K L x v • u := by
  obtain ⟨c, a⟩ := (finrank_eq_one_iff_of_nonzero' ⟨u, hu⟩ (b ∘ congrArg Subtype.val)).1
    (finrank_rootSpace_eq_one α hα) ⟨x, hx⟩
  have e : x = c • u := (congrArg Subtype.val a).symm; rw [e]; simp [d]
private lemma dM {α : Weight K H L} (hα : α.IsNonZero) {u v x : L}
  (hv : v ∈ rootSpace H (-α)) (hv0 : v ≠ 0) (hk : yI K L u v = 1)
  (hx : x ∈ rootSpace H (-α)) : x = yI K L x u • v :=
  cY H hα.neg hv hv0 ((traceForm_comm K L L v u).trans hk) hx
private noncomputable def dN (b : (rootSystem H).Base)
    (e f : yW (rootSystem H) b → L) (he : ∀ α, e α ∈ rootSpace H α.1.1 ∧ e α ≠ 0)
    (hf : ∀ α, f α ∈ rootSpace H (-α.1.1) ∧ f α ≠ 0)
    (hk : ∀ α, yI K L (e α) (f α) = 1) :
    Basis (yW (rootSystem H) b) K (maxNilpotent H b) :=
  Basis.mk (v := fun α => ⟨e α, Submodule.mem_iSup_of_mem α (he α).1⟩)
    (Fintype.linearIndependent_iff.2 fun c hc α => by
      have hp : yI K L (∑ β, c β • e β) (f α) = 0 := by
        rw [show ∑ β, c β • e β = 0 by simpa using congrArg Subtype.val hc]; simp
      simp only [map_sum, MS, LU, LS, smul_eq_mul] at hp; rwa [sum_eq_single α (fun β _ hn => by
        rw [aW H (he β).1 (hf α).1 fun a => hn (SX (SX
          (Weight.ext fun t => add_neg_eq_zero.1 (CF a t)))), M0]) yM,
        hk α, M2] at hp)
    fun ⟨x, g⟩ _ => by
      let d := Submodule.span K (Set.range fun α =>
        (⟨e α, Submodule.mem_iSup_of_mem α (he α).1⟩ : maxNilpotent H b))
      obtain ⟨z, a, e⟩ := (show maxNilpotentSubmodule H b ≤
          d.map (maxNilpotent H b).toSubmodule.subtype from iSup_le fun α y hy =>
        ⟨yI K L y (f α) • ⟨e α, Submodule.mem_iSup_of_mem α (he α).1⟩,
          d.smul_mem _ (Submodule.subset_span ⟨α, rfl⟩),
          (cY H (mem_filter.1 α.1.2).2 (he α).1 (he α).2 (hk α) hy).symm⟩) g
      exact (SX e : z = ⟨x, g⟩) ▸ a
private lemma d9 (b : (rootSystem H).Base)
  (e f : yW (rootSystem H) b → L) (he : ∀ α, e α ∈ rootSpace H α.1.1 ∧ e α ≠ 0)
  (hf : ∀ α, f α ∈ rootSpace H (-α.1.1) ∧ f α ≠ 0) (hk : ∀ α, yI K L (e α) (f α) = 1)
  {α β γ : yW (rootSystem H) b} (jn : IsPosRootSum (rootSystem H) b α β γ) :
  ∃ q : ℚ, 0 < q ∧ -(yI K L ⁅e α, e β⁆ (f γ) * yI K L ⁅f α, f β⁆ (e γ)) = (q : K) :=
  let kf (x y : L) : K := yI K L x y
  let P := rootSystem H; have hαz := (z1.1 α.1.2).2; have hγz := (z1.1 γ.1.2).2
  have a : (γ.1.1 : H → K) = α.1.1 + β.1.1 := funext (LinearMap.congr_fun jn)
  let t : H := (cartanEquivDual H).symm α.1.1
  let Sα : ℕ := ∑ μ : H.root, (P.pairingIn ℤ μ α.1).natAbs ^ 2
  have k : 0 < Sα := lt_of_lt_of_le (by rw [P.pairingIn_same ℤ α.1]; norm_num)
    (single_le_sum (f := fun μ : H.root => (P.pairingIn ℤ μ α.1).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (MU α.1))
  let c : K := (2 : K) * (α.1.1 t)⁻¹
  have jc : coroot α.1.1 = c • t := by
    change (2 : ℕ) • ((α.1.1 t)⁻¹ • t) = _; rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, SM]
  have jd : c = (Sα : K) / 2 := by
    have hS : kf (coroot α.1.1 : L) (coroot α.1.1 : L) = Sα := by
      change ((yI K L).restrict H) (coroot α.1.1) (coroot α.1.1) = _
      rw [restrict_killingForm_eq_sum, LU, LU,
        ← sum_coe_sort (s := H.root)]; push_cast [Sα]; refine sum_congr rfl fun μ _ => ?_
      have hp : (μ.1 (coroot α.1.1) : K) = (P.pairingIn ℤ μ α.1 : ℤ) :=
        (P.algebraMap_pairingIn ℤ μ α.1).symm
      change (μ.1 (coroot α.1.1) : K) * (μ.1 (coroot α.1.1) : K) = _
      rw [hp, ← sq, ← Int.cast_pow, ← Int.natAbs_sq]; norm_cast
    conv_lhs at hS => arg 1; rw [jc]
    dsimp only [kf] at hS
    rw [Submodule.coe_smul_of_tower, MS, LS, smul_eq_mul,
      show yI K L (t : L) (coroot α.1.1 : L) = α.1.1 (coroot α.1.1) by
        change (cartanEquivDual H t) _ = _; simp [t],
      root_apply_coroot hαz] at hS; linear_combination hS / 2
  let f' : L := c • f α; have hT : IsSl2Triple (coroot α.1.1 : L) (e α) f' :=
    { h_ne_zero := fun h0 => (two_ne_zero : (2 : K) ≠ 0) (by
        have y := root_apply_coroot hαz
        rw [show coroot α.1.1 = 0 from SX h0, MZ] at y; exact y.symm)
      lie_e_f := by
        simp only [f', lie_smul, hk α, one_smul, c,
          lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg (he α).1 (hf α).1]
        change ((2 : K) * (α.1.1 t)⁻¹) • (t : L) = ↑((2 : ℕ) • ((α.1.1 t)⁻¹ • t))
        rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, SM]
      lie_h_e_nsmul := by
        have w : ⁅(coroot α.1.1 : L), e α⁆ = α.1.1 (coroot α.1.1) • e α :=
          lie_eq_smul_of_mem_rootSpace (he α).1 (coroot α.1.1)
        rw [w, root_apply_coroot hαz, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]
      lie_h_f_nsmul := by
        have w : ⁅(coroot α.1.1 : L), f α⁆ = (-(α.1.1 (coroot α.1.1))) • f α :=
          lie_eq_smul_of_mem_rootSpace (hf α).1 (coroot α.1.1)
        change ⁅(coroot α.1.1 : L), c • f α⁆ = -((2 : ℕ) • (c • f α))
        rw [lie_smul, w, root_apply_coroot hαz, neg_smul, smul_neg,
          ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, smul_comm] }
  have ⟨v₀, x₀, x₀0⟩ := (chainTop α.1.1 β.1.1).exists_ne_zero
  have d : hT.HasPrimitiveVectorWith v₀ (chainLength α.1.1 β.1.1 : K) :=
    { ne_zero := x₀0, lie_h := (chainLength_smul α.1.1 β.1.1 x₀).symm
      lie_e := by
        have g := lie_mem_genWeightSpace_of_mem_genWeightSpace (he α).1 x₀
        rwa [genWeightSpace_add_chainTop α.1.1 β.1.1 hαz] at g }
  (by
  set qn := LieModule.chainTopCoeff α.1.1 β.1.1; set j := LieModule.chainBotCoeff α.1.1 β.1.1
  have := IsKilling.chainBotCoeff_add_chainTopCoeff α.1.1 β.1.1
  have jm : 1 ≤ qn := Nat.pos_of_ne_zero fun h0 => (he γ).2 <| by
    have hb := genWeightSpace_chainTopCoeff_add_one_nsmul_add α.1.1 β.1.1 hαz
    rw [show LieModule.chainTopCoeff α.1.1 β.1.1 = 0 from h0, zero_add, one_smul] at hb
    have hγ : e γ ∈ genWeightSpace L (γ.1.1 : H → K) := (he γ).1; rwa [a, hb] at hγ
  obtain ⟨m, g⟩ : ∃ m, qn = m + 1 := ⟨qn - 1, by omega⟩
  obtain ⟨vq, hvq⟩ : ∃ vq : L, vq = (toEnd K L L f' ^ qn) v₀ := ⟨_, rfl⟩
  have je : ⁅f', ⁅e α, vq⁆⁆ = ((qn * (j + 1) : ℕ) : K) • vq := by
    rw [show ⁅e α, vq⁆ = _ by simpa [hvq, g] using d.lie_e_pow_succ_toEnd_f m, lie_smul,
      d.lie_f_pow_toEnd_f m, show (toEnd K L L f' ^ (m + 1)) v₀ = vq by rw [hvq, g],
      show chainLength α.1.1 β.1.1 = j + m + 1 by omega, g]; congr 1; push_cast; ring
  have jf : vq ∈ rootSpace H β.1.1 := by
    rw [hvq]; have g := toEnd_pow_apply_mem (show f' ∈ rootSpace H (-α.1.1) from MM _ c (hf α).1)
      x₀ qn
    have hw : qn • -(α.1.1 : H → K) + chainTop α.1.1 β.1.1 = β.1.1 := by
      rw [coe_chainTop', smul_neg, neg_add_cancel_left]
    rwa [hw] at g
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' ⟨vq, jf⟩
    (fun h => d.pow_toEnd_f_ne_zero_of_eq_nat rfl (by omega)
      (hvq.symm.trans (congrArg Subtype.val h)))).1
    (finrank_rootSpace_eq_one β.1.1 (z1.1 β.1.2).2) ⟨e β, (he β).1⟩
  have p : c * kf ⁅f α, ⁅e α, e β⁆⁆ (f β) = ((qn * (j + 1) : ℕ) : K) := by
    have jg : e β = r • vq := (congrArg Subtype.val hr).symm
    have w := congrArg (fun z => kf z (f β))
      (show ⁅f', ⁅e α, e β⁆⁆ = ((qn * (j + 1) : ℕ) : K) • e β by
        rw [jg, lie_smul, lie_smul, je, smul_comm])
    simpa [f', kf, smul_lie, smul_eq_mul, hk β] using w
  have jh : kf ⁅f α, ⁅e α, e β⁆⁆ (f β) =
      -(kf ⁅e α, e β⁆ (f γ) * kf ⁅f α, f β⁆ (e γ)) := by
    have e1 := cY H hγz (he γ).1 (he γ).2 (hk γ)
      (show ⁅e α, e β⁆ ∈ rootSpace H γ.1.1 by rw [a]; exact aX H (he α).1 (he β).1)
    have e2 := dM H hγz (hf γ).1 (hf γ).2 (hk γ)
      (show ⁅f α, f β⁆ ∈ rootSpace H (-γ.1.1) by
        rw [show (-(γ.1.1 : H → K)) = -α.1.1 + -β.1.1 by rw [a, neg_add]]
        exact aX H (hf α).1 (hf β).1)
    have k1 : kf ⁅f α, ⁅e α, e β⁆⁆ (f β) =
        kf ⁅e α, e β⁆ (f γ) * kf ⁅f α, e γ⁆ (f β) := by
      have := congrArg (fun z => killingForm K L ⁅f α, z⁆ (f β)) e1; simpa [smul_eq_mul] using this
    have k2 : kf (e γ) ⁅f α, f β⁆ = kf ⁅f α, f β⁆ (e γ) := by
      have := congrArg (killingForm K L (e γ)) e2; simpa [smul_eq_mul, hk γ] using this
    rw [k1]; dsimp only [kf] at k2 ⊢
    rw [traceForm_apply_lie_apply' K L L (f α) (e γ) (f β), k2, mul_neg]
  refine ⟨(2 * (qn * (j + 1)) : ℚ) / Sα, div_pos (by positivity) (by exact_mod_cast k), ?_⟩
  rw [jh, jd] at p; have jj : (Sα : K) ≠ 0 := Nat.cast_ne_zero.2 k.ne'
  have y : -(kf ⁅e α, e β⁆ (f γ) * kf ⁅f α, f β⁆ (e γ)) * Sα =
      2 * ((qn * (j + 1) : ℕ) : K) := by linear_combination 2 * p
  rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff jj]; exact y.trans (by push_cast; ring))
private lemma dv (b : (rootSystem H).Base)
  (e f : yW (rootSystem H) b → L) (he : ∀ α, e α ∈ rootSpace H α.1.1 ∧ e α ≠ 0)
  (hf : ∀ α, f α ∈ rootSpace H (-α.1.1) ∧ f α ≠ 0) (hk : ∀ α, yI K L (e α) (f α) = 1)
  (p q r s : yW (rootSystem H) b) (jv : ¬ (p = r ∧ q = s)) (jw : ¬ (p = s ∧ q = r)) :
    let N x y g := yI K L ⁅e x, e y⁆ (f g); let M x y g := yI K L ⁅f x, f y⁆ (e g)
    (∑ g, N p q g * M r s g) - ∑ u, (N q u r * M s u p - N p u r * M s u q -
      N q u s * M r u p + N p u s * M r u q) = 0 := by
  classical
  let kf (x y : L) : K := yI K L x y
  intro N M; let P := rootSystem H
  have k : ∀ {x y : yW P b}, (x.1.1 : H → K) = y.1.1 → x = y := fun h => SX (SX (Weight.ext (CF h)))
  have j : ∀ x y g : yW P b, (x.1.1 : H → K) + y.1.1 ≠ g.1.1 → N x y g = 0 := fun x y g h =>
    aW H (aX H (he x).1 (he y).1) (hf g).1
      fun z => h (funext fun t => add_neg_eq_zero.1 (CF z t))
  have jc : ∀ x y g : yW P b, (x.1.1 : H → K) + y.1.1 ≠ g.1.1 → M x y g = 0 := fun x y g h =>
    aW H (aX H (hf x).1 (hf y).1) (he g).1 fun z => h <|
      funext fun t => by have h1 : -(x.1.1 t) + -(y.1.1 t) + g.1.1 t = 0 := CF z t
                         change x.1.1 t + y.1.1 t = g.1.1 t; linear_combination -h1
  have jj : ∀ x u : yW P b, (x.1.1 : H → K) + u.1.1 ≠ x.1.1 := fun _ u h =>
    (z1.1 u.1.2).2 <| funext fun t => add_left_cancel ((CF h t).trans (A0 _).symm)
  have jg : ∀ x y g, N y x g = -N x y g := fun x y _ => by
    dsimp only [N]; rw [← lie_skew (e y) (e x), map_neg, LN]
  have jh : ∀ x y g, M y x g = -M x y g := fun x y _ => by
    dsimp only [M]; rw [← lie_skew (f y) (f x), map_neg, LN]
  have jd : ∀ x u, N x u x = 0 := fun x u => j x u x (jj x u)
  have je : ∀ x u, M x u x = 0 := fun x u => jc x u x (jj x u)
  have jf : ∀ a b' c, b' ≠ c → (∑ g, N a b' g * M a c g = 0) ∧
      (∑ u, N b' u a * M c u a = 0) ∧ ∑ u, N a u c * M a u b' = 0 := fun a b' c h =>
    ⟨SZ fun g _ => if e : (a.1.1 : H → K) + b'.1.1 = g.1.1 then by
        rw [jc a c g fun e2 => h (k (add_left_cancel (e.trans e2.symm))), M0]
      else by rw [j a b' g e, M1],
     SZ fun u _ => if e : (b'.1.1 : H → K) + u.1.1 = a.1.1 then by
        rw [jc c u a fun e2 => h (k (add_right_cancel (e.trans e2.symm))), M0]
      else by rw [j b' u a e, M1],
     SZ fun u _ => if e : (a.1.1 : H → K) + u.1.1 = c.1.1 then by
        rw [jc a u b' fun e2 => h (k (e2.symm.trans e)), M0]
      else by rw [j a u c e, M1]⟩
  by_cases h : p = r ∨ p = s ∨ q = r ∨ q = s
  · rcases h with rfl | rfl | rfl | rfl
    · obtain ⟨a, c, d⟩ := jf p q s fun e => jv ⟨rfl, e⟩
      simp only [sum_sub_distrib, SA, jd, je, M0, M1, sum_const_zero, a, c, d]; ring
    · obtain ⟨a, c, d⟩ := jf p q r fun e => jw ⟨rfl, e⟩
      simp only [sum_sub_distrib, SA, jd, je, jh p r, M0, M1,
        mul_neg, sum_neg_distrib, sum_const_zero, a, c, d]; ring
    · obtain ⟨a, c, d⟩ := jf q p s fun e => jw ⟨e, rfl⟩
      simp only [sum_sub_distrib, SA, jd, je, jg q p, M0, M1,
        neg_mul, sum_neg_distrib, sum_const_zero, a, c, d]; ring
    · obtain ⟨a, c, d⟩ := jf q p r fun e => jv ⟨e, rfl⟩
      simp only [sum_sub_distrib, SA, jd, je, jg q p, jh q r, M0, M1,
        neg_mul, mul_neg, sum_neg_distrib, sum_const_zero, a, c, d]; ring
  rcases not_or.1 h with ⟨js, h⟩; rcases not_or.1 h with ⟨_, h⟩; have jq := (not_or.1 h).1
  have jr : kf ⁅⁅e p, e q⁆, f r⁆ (f s) = ∑ g, N p q g * M r s g := by
    dsimp only [kf]; rw [traceForm_apply_lie_apply K L L ⁅e p, e q⁆ (f r) (f s)]
    have hm := aX H (he p).1 (he q).1
    by_cases hb : rootSpace H (p.1.1 + q.1.1) = ⊥
    · change ⁅e p, e q⁆ ∈ rootSpace H _ at hm; rw [hb, LieSubmodule.mem_bot] at hm; simp [N, hm]
    obtain ⟨g, hg, _⟩ := c7 H b p q hb; rw [sum_eq_single g (fun x _ hn => by
      rw [j p q x fun e => hn (k (by rw [← e, hg]; rfl)), M1]) yM]
    conv_lhs => arg 1; rw [cY H (z1.1 g.1.2).2 (he g).1 (he g).2 (hk g)
      (show ⁅e p, e q⁆ ∈ rootSpace H g.1.1 by rw [hg]; exact hm)]
    rw [MS, LS, smul_eq_mul, traceForm_comm K L L (e g)]
  have jm : ∀ a c : yW P b, a ≠ r → kf ⁅⁅e a, f r⁆, e c⁆ (f s) =
      -(∑ u, N c u s * M r u a) - ∑ u, N a u r * M s u c := fun a c jt => by
    have hm := aX H (he a).1 (hf r).1; have jn : (a.1.1 : H → K) + -r.1.1 ≠ 0 := fun z =>
      jt (k (funext fun t => add_neg_eq_zero.1 (CF z t)))
    have w1 : ∀ {u : yW P b}, (r.1.1 : H → K) + u.1.1 = a.1.1 →
        (u.1.1 : H → K) = a.1.1 + -r.1.1 := fun h => by rw [← h]; abel
    have w2 : ∀ {u : yW P b}, (a.1.1 : H → K) + u.1.1 = r.1.1 →
        -(u.1.1 : H → K) = a.1.1 + -r.1.1 := fun h => by rw [← h]; abel
    by_cases hb : rootSpace H ((a.1.1 : H → K) + -r.1.1) = ⊥
    · change ⁅e a, f r⁆ ∈ rootSpace H _ at hm; rw [hb, LieSubmodule.mem_bot] at hm
      rw [hm, SZ fun u _ => by rw [jc r u a fun h => (he u).2 (by
          have := (he u).1; rwa [w1 h, hb] at this), M0],
        SZ fun u _ => by rw [j a u r fun h => (hf u).2 (by
          have := (hf u).1; rwa [w2 h, hb] at this), M1]]; simp [kf]
    let wr : H.root := ⟨⟨_, hb⟩, z1.2 ⟨MU _, jn⟩⟩
    have jp : ∀ {u : yW P b} {w : H.root}, (u.1.1 : H → K) = -(w.1 : H → K) → b.IsPos w →
        False := fun {u w} hw hp => aa b hp ((P.root.injective
      (by rw [RP P, RS P]; exact LX (CF hw)) : u.1 = _) ▸ u.2)
    rcases Base.IsPos.or_neg b wr with hp | hn
    · let u₀ : yW P b := ⟨wr, hp⟩
      rw [sum_eq_single u₀ (fun u _ hn => by rw [jc r u a fun h => hn (k (w1 h)), M0])
          (by simp),
        SZ fun u _ => by rw [j a u r fun h => jp
          (funext fun t => neg_eq_iff_eq_neg.1 (CF (w2 h) t)) hp, M1],
        sub_zero, cY H (show u₀.1.1.IsNonZero from jn) (he u₀).1 (he u₀).2 (hk u₀)
          (show ⁅e a, f r⁆ ∈ rootSpace H u₀.1.1 from hm), smul_lie]
      dsimp only [kf]; rw [MS,
        LS, smul_eq_mul, traceForm_apply_lie_apply K L L (e a) (f r) (f u₀),
        traceForm_comm K L L (e a)]; change M r u₀ a * N u₀ c s = _; rw [jg c u₀ s]; ring
    · let u₀ : yW P b := ⟨yA P wr wr, hn⟩
      have hu : (u₀.1.1 : H → K) = -((a.1.1 : H → K) + -(r.1.1 : H → K)) := funext fun t => by
        have h := LinearMap.congr_fun (RP P wr wr) t; rw [RS P] at h; exact h
      rw [SZ fun u _ => by rw [jc r u a fun h => jp
          (show (u.1.1 : H → K) = -(u₀.1.1 : H → K) by rw [w1 h, hu, neg_neg]) hn,
          M0], sum_eq_single u₀ (fun u _ ju => by
          rw [j a u r fun h => ju (k (by rw [hu, ← w2 h, neg_neg])), M1]) yM,
        neg_zero, zero_sub, dM H (z1.1 u₀.1.2).2 (hf u₀).1 (hf u₀).2 (hk u₀)
          (show ⁅e a, f r⁆ ∈ rootSpace H (-u₀.1.1) by rwa [hu, neg_neg]),
        smul_lie]; dsimp only [kf]; rw [MS, LS, smul_eq_mul,
        show yI K L ⁅e a, f r⁆ (e u₀) = -N a u₀ r from (traceForm_apply_lie_apply' K L L (e a)
          (f r) (e u₀)).trans (congrArg Neg.neg (traceForm_comm K L L (f r) _)),
        show yI K L ⁅f u₀, e c⁆ (f s) = M s u₀ c from ((traceForm_apply_lie_apply' K L L (f u₀)
          (e c) (f s)).trans (congrArg Neg.neg (traceForm_comm K L L (e c) _))).trans
          (by change -M u₀ s c = _; rw [jh s u₀ c, neg_neg])]; ring
  have hj : ⁅⁅e p, e q⁆, f r⁆ = ⁅⁅e p, f r⁆, e q⁆ - ⁅⁅e q, f r⁆, e p⁆ := by
    have h3 := leibniz_lie (f r) (e p) (e q)
    have e1 : ⁅f r, e p⁆ = -⁅e p, f r⁆ := (lie_skew _ _).symm
    have e2 : ⁅f r, e q⁆ = -⁅e q, f r⁆ := (lie_skew _ _).symm
    have e3 : ⁅f r, ⁅e p, e q⁆⁆ = -⁅⁅e p, e q⁆, f r⁆ := (lie_skew _ _).symm
    have e4 : ⁅e p, ⁅e q, f r⁆⁆ = -⁅⁅e q, f r⁆, e p⁆ := (lie_skew _ _).symm
    rw [e3, e1, e2, neg_lie, lie_neg, e4, neg_neg] at h3
    exact (neg_eq_iff_eq_neg.1 h3).trans (by abel)
  have ht := jr.symm.trans (hj ▸ (LinearMap.congr_fun ((yI K L).map_sub _ _) (f s)).trans
    (congrArg₂ HSub.hSub (jm p q js) (jm q p jq)))
  simp only [sum_sub_distrib, SA] at ht ⊢; linear_combination ht
end SemisimpleKostant
private lemma dE {K : Type u} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] (a b c d g h : ι)
  (jd : a ≠ b) (jc : c ≠ d) (v : a8 K ι) :
  a5 K a (a5 K b (a3 K g (a5 K h (a3 K d (a3 K c v))))) +
    a5 K h (a3 K d (a3 K c (a5 K a (a5 K b (a3 K g v))))) =
  (if g = h then a5 K a (a5 K b (a3 K d (a3 K c v))) else 0) -
    (if b = d then a5 K h (a5 K a (a3 K c (a3 K g v))) else 0) +
    (if b = c then a5 K h (a5 K a (a3 K d (a3 K g v))) else 0) +
    (if a = d then a5 K h (a5 K b (a3 K c (a3 K g v))) else 0) -
    (if a = c then a5 K h (a5 K b (a3 K d (a3 K g v))) else 0) +
    (if a = c ∧ b = d then a5 K h (a3 K g v) else 0) -
    (if a = d ∧ b = c then a5 K h (a3 K g v) else 0) :=
  have j : ∀ x y (w : a8 K ι), a3 K y (a5 K x w) =
      (if x = y then w else 0) - a5 K x (a3 K y w) := fun x y w =>
    eq_sub_of_add_eq' (cv x y w)
  have f : ∀ x y (w : a8 K ι), a5 K x (a3 K y w) =
      (if x = y then w else 0) - a3 K y (a5 K x w) := fun x y w =>
    eq_sub_of_add_eq (cv x y w)
  have t : ∀ x (u : a8 K ι), a5 K x (a3 K d (a3 K c u)) =
      (if x = d then a3 K c u else 0) - (if x = c then a3 K d u else 0) +
      a3 K d (a3 K c (a5 K x u)) := fun x u => by
    rw [f x d, f x c, map_sub]; by_cases e : x = c
    · simp [e]; abel
    · simp [e]
  have z : ∀ (P : Prop) [Decidable P] y (w : a8 K ι), a5 K a (if P then a3 K y w else 0) =
      (if P then if a = y then w else 0 else 0) - if P then a3 K y (a5 K a w) else 0 :=
    fun P _ y w => by by_cases p : P <;> simp [p, f a y]
  have h0 : a5 K a (a5 K b (a3 K g (a5 K h (a3 K d (a3 K c v))))) =
      (if g = h then a5 K a (a5 K b (a3 K d (a3 K c v))) else 0) -
      a5 K h (a5 K a (a5 K b (a3 K d (a3 K c (a3 K g v))))) := by
    rw [j h g, map_sub, map_sub, show a5 K a (a5 K b (if h = g then a3 K d (a3 K c v) else 0)) =
        if g = h then a5 K a (a5 K b (a3 K d (a3 K c v))) else 0 by
      by_cases e : g = h <;> simp [e, eq_comm]]; congr 1
    rw [bf b h, map_neg, bf a h, neg_neg, aP g d,
      map_neg, map_neg, map_neg, aP g c, map_neg, map_neg, map_neg, map_neg, neg_neg]
  (by
  rw [h0]; set w := a3 K g v; rw [show a5 K a (a5 K b (a3 K d (a3 K c w))) =
      (if b = d then a5 K a (a3 K c w) else 0) - (if b = c then a5 K a (a3 K d w) else 0) -
      (if a = d then a5 K b (a3 K c w) else 0) + (if a = c then a5 K b (a3 K d w) else 0) -
      (if a = c ∧ b = d then w else 0) + (if a = d ∧ b = c then w else 0) +
      a3 K d (a3 K c (a5 K a (a5 K b w))) by
    rw [t b w, MD, map_sub, t a, z (b = d) c w, z (b = c) d w]
    by_cases k : b = d <;> by_cases q : b = c <;> by_cases r : a = d <;> by_cases s : a = c
    all_goals first
      | exact (jd (s.trans q.symm)).elim | exact (jd (r.trans k.symm)).elim
      | exact (jc (k.symm.trans q)).elim | exact (jc (r.symm.trans s)).elim
      | (rw [j a c w, j a d w, j b c w, j b d w]
         simp only [k, q, r, s, jc, jc.symm, ↓reduceIte, and_self, and_false, false_and]; abel)]
  simp only [MD, map_sub, apply_ite (a5 K h), MZ]; abel)
private lemma fA {K : Type u} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (N M : ι → ι → ι → K)
  (jh : ∀ x y g, N y x g = -N x y g) (jj : ∀ x y g, M y x g = -M x y g)
  (jm : ∀ x g, N x x g = 0) (jn : ∀ x g, M x x g = 0)
  (jp : ∀ a b g h, g ≠ h → N a b g * M a b h = 0) (v : a8 K ι) :
  (∑ t : ι × ι × ι, ∑ u : ι × ι × ι, (N t.1 t.2.1 t.2.2 * M u.1 u.2.1 u.2.2) •
    (a5 K t.1 (a5 K t.2.1 (a3 K t.2.2 (a5 K u.2.2 (a3 K u.2.1 (a3 K u.1 v))))) +
     a5 K u.2.2 (a3 K u.2.1 (a3 K u.1 (a5 K t.1 (a5 K t.2.1 (a3 K t.2.2 v))))))) =
  (∑ p, ∑ q, ∑ r, ∑ s, ((∑ g, N p q g * M r s g) - ∑ u, (N q u r * M s u p -
    N p u r * M s u q - N q u s * M r u p + N p u s * M r u q)) •
    a5 K p (a5 K q (a3 K s (a3 K r v)))) +
  (2 : K) • ∑ a, ∑ b, ∑ g, (N a b g * M a b g) • a5 K g (a3 K g v) :=
  let T3 := ι × ι × ι
  have ⟨Q, hQ⟩ : ∃ Q : ι → ι → ι → ι → a8 K ι,
    ∀ p q r s, Q p q r s = a5 K p (a5 K q (a3 K s (a3 K r v))) := ⟨_, fun _ _ _ _ => rfl⟩
  let j (t u : T3) : K := N t.1 t.2.1 t.2.2 * M u.1 u.2.1 u.2.2
  let k : T3 ≃ T3 := ⟨fun ⟨x, y, z⟩ => ⟨y, x, z⟩, fun ⟨x, y, z⟩ => ⟨y, x, z⟩,
    fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  let w (t u : T3) := if t.2.1 = u.2.1 then Q u.2.2 t.1 t.2.2 u.1 else 0
  let fD (t u : T3) := if t.1 = u.1 ∧ t.2.1 = u.2.1 then a5 K u.2.2 (a3 K t.2.2 v) else 0
  let B0 := ∑ a, ∑ b, ∑ c, ∑ g, ∑ h, (N a b g * M c b h) • Q h a g c
  let D0 := ∑ a, ∑ b, ∑ g, (N a b g * M a b g) • a5 K g (a3 K g v)
  have jc : ∀ (F : T3 → T3 → a8 K ι) (e₁ e₂ : T3 ≃ T3) (s : K),
      (∀ t u, j (e₁.symm t) (e₂.symm u) = s * j t u) →
      (∑ t, ∑ u, j t u • F (e₁ t) (e₂ u)) = s • ∑ t, ∑ u, j t u • F t u := fun F e₁ e₂ s hs => by
    rw [← Equiv.sum_comp e₁.symm, smul_sum]; refine sum_congr rfl fun t _ => ?_
    rw [← Equiv.sum_comp e₂.symm, smul_sum]; refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.apply_symm_apply, hs, mul_smul]
  have sR : ∀ t u, j t (k.symm u) = (-1 : K) * j t u := fun _ ⟨_, _, _⟩ => by
    dsimp [j, k]; rw [jj]; ring
  have sL : ∀ t u, j (k.symm t) u = (-1 : K) * j t u := fun ⟨_, _, _⟩ _ => by
    dsimp [j, k]; rw [jh]; ring
  have s2 : ∀ t u, j (k.symm t) (k.symm u) = (1 : K) * j t u := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by
    dsimp [j, k]; rw [jh, jj]; ring
  have h1 : (∑ t : T3, ∑ u : T3, j t u • (a5 K t.1 (a5 K t.2.1 (a3 K t.2.2
        (a5 K u.2.2 (a3 K u.2.1 (a3 K u.1 v))))) + a5 K u.2.2 (a3 K u.2.1 (a3 K u.1
        (a5 K t.1 (a5 K t.2.1 (a3 K t.2.2 v))))))) =
      (∑ p, ∑ q, ∑ r, ∑ s, (∑ g, N p q g * M r s g) • Q p q r s) - (4 : K) • B0 + (2 : K) • D0 := by
    have jf : ∀ t u : T3, j t u • (a5 K t.1 (a5 K t.2.1 (a3 K t.2.2
          (a5 K u.2.2 (a3 K u.2.1 (a3 K u.1 v))))) + a5 K u.2.2 (a3 K u.2.1 (a3 K u.1
          (a5 K t.1 (a5 K t.2.1 (a3 K t.2.2 v)))))) =
        j t u • (if t.2.2 = u.2.2 then Q t.1 t.2.1 u.1 u.2.1 else 0) - j t u • w t u +
        j t u • w t (k u) + j t u • w (k t) u - j t u • w (k t) (k u) +
        j t u • fD t u - j t u • fD t (k u) := fun ⟨a, b, g⟩ ⟨c, d, h⟩ => by
      by_cases ab : a = b
      · subst ab; simp only [j, jm, M1, zero_smul, sub_zero, A0]
      by_cases cd : c = d
      · subst cd; simp only [j, jn, M0, zero_smul, sub_zero, A0]
      simp only [w, fD, k, Equiv.coe_fn_mk, hQ, dE a b c d g h ab cd v, smul_add, smul_sub]
    simp only [jf, sum_sub_distrib, SA]
    have r1 := jc w (Equiv.refl T3) k (-1) sR; dsimp only [Equiv.refl_apply] at r1
    have r2 := jc w k (Equiv.refl T3) (-1) sL; dsimp only [Equiv.refl_apply] at r2
    have r3 := jc w k k 1 s2
    have r4 := jc fD (Equiv.refl T3) k (-1) sR; dsimp only [Equiv.refl_apply] at r4
    rw [r1, r2, r3, r4, show (∑ t : T3, ∑ u : T3, j t u • w t u) = B0 by
        simp only [T3, Fintype.sum_prod_type, j, w, smul_ite, smul_zero, B0]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
          sum_comm.trans (sum_congr rfl fun c _ => sum_congr rfl fun g _ => ?_)
        rw [sum_comm]; simp only [sum_ite_eq, MU, ↓reduceIte],
      show (∑ t : T3, ∑ u : T3, j t u • fD t u) = D0 by
        simp only [T3, Fintype.sum_prod_type, j, fD, smul_ite, smul_zero, D0]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun g _ => ?_
        rw [sum_eq_single a (fun c _ hc => SZ fun _ _ => SZ fun _ _ =>
            if_neg fun h => hc h.1.symm) yM,
          sum_eq_single b (fun d _ hd => SZ fun _ _ => if_neg fun h => hd h.2.symm) yM,
          sum_eq_single g (fun h _ hn => by simp [jp a b g h hn.symm]) yM]
        simp,
      show (∑ t : T3, ∑ u : T3, j t u • if t.2.2 = u.2.2 then Q t.1 t.2.1 u.1 u.2.1 else 0) =
          ∑ p, ∑ q, ∑ r, ∑ s, (∑ g, N p q g * M r s g) • Q p q r s by
        simp only [T3, Fintype.sum_prod_type, j, smul_ite, smul_zero, sum_ite_eq, MU,
          ↓reduceIte, sum_smul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)]
    simp only [neg_one_smul, one_smul, show (4 : K) = 1 + 1 + 1 + 1 by norm_num,
      add_smul, two_smul]; abel
  let T p q r s := (∑ u, N q u r * M s u p) • Q p q r s
  have jd (p q r s) : Q q p r s = -Q p q r s := by rw [hQ, hQ]; exact bf q p _
  have je (p q r s) : Q p q s r = -Q p q r s := by rw [hQ, hQ, aP r s v, map_neg, map_neg]
  have hr : B0 = ∑ p, ∑ q, ∑ r, ∑ s, T p q r s := by
    simp only [B0, T, sum_smul]; have jg : ∀ f : ι → ι → ι → a8 K ι,
        (∑ b, ∑ c, ∑ g, f b c g) = ∑ g, ∑ c, ∑ b, f b c g := fun _ =>
      (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm
    have s4 : ∀ f : ι → ι → ι → ι → a8 K ι,
        (∑ b, ∑ c, ∑ g, ∑ h, f b c g h) = ∑ h, ∑ b, ∑ c, ∑ g, f b c g h := fun _ =>
      (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans sum_comm
    exact (sum_congr rfl fun a _ => s4 _).trans
      (sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => jg _))
  have h2 : (4 : K) • B0 = ∑ p, ∑ q, ∑ r, ∑ s, (∑ u, (N q u r * M s u p - N p u r * M s u q -
      N q u s * M r u p + N p u s * M r u q)) • Q p q r s := by
    simp_rw [sub_eq_add_neg, sum_add_distrib, sum_neg_distrib, add_smul, neg_smul, sum_add_distrib]
    rw [show (∑ p, ∑ q, ∑ r, ∑ s, -((∑ u, N p u r * M s u q) • Q p q r s)) =
          ∑ p, ∑ q, ∑ r, ∑ s, T p q r s from sum_comm.trans <| sum_congr rfl fun p _ =>
            sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by
              rw [jd p q, smul_neg, neg_neg],
      show (∑ p, ∑ q, ∑ r, ∑ s, -((∑ u, N q u s * M r u p) • Q p q r s)) =
          ∑ p, ∑ q, ∑ r, ∑ s, T p q r s from sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
            sum_comm.trans <| sum_congr rfl fun r _ => sum_congr rfl fun s _ => by
              rw [je p q r s, smul_neg, neg_neg],
      show (∑ p, ∑ q, ∑ r, ∑ s, (∑ u, N p u s * M r u q) • Q p q r s) =
          ∑ p, ∑ q, ∑ r, ∑ s, T p q r s from sum_comm.trans <| sum_congr rfl fun p _ =>
            sum_congr rfl fun q _ => sum_comm.trans <| sum_congr rfl fun r _ =>
              sum_congr rfl fun s _ => by
                rw [jd p q, smul_neg, je p q r s, smul_neg, neg_neg],
      ← hr, show (4 : K) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  (by
  rw [h1, h2]; congr 1; rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ => ?_
  rw [← sum_sub_distrib]; refine sum_congr rfl fun q _ => ?_
  rw [← sum_sub_distrib]; refine sum_congr rfl fun r _ => ?_
  rw [← sum_sub_distrib]; refine sum_congr rfl fun s _ => by rw [← sub_smul, hQ])
private lemma fP {K : Type u} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (N M : ι → ι → ι → K) (je : ∀ x y g, N y x g = -N x y g) (jd : ∀ x y g, M y x g = -M x y g)
  (jf : ∀ x g, N x x g = 0) (jh : ∀ x g, M x x g = 0)
  (jj : ∀ a c g h, g ≠ h → N a c g * M a c h = 0) (jg : ∀ x u, N x u x = 0)
  (hJ : ∀ p q r s, p ≠ q → r ≠ s → ¬(r = p ∧ s = q) → ¬(r = q ∧ s = p) →
    (∑ g, N p q g * M r s g) - ∑ u, (N q u r * M s u p -
      N p u r * M s u q - N q u s * M r u p + N p u s * M r u q) = 0)
  (iS : ι → K) (S : Finset ι) (jc : ∀ a, iS a = if a ∈ S then 1 else 0) :
  (∑ t : ι × ι × ι, ∑ u : ι × ι × ι, (N t.1 t.2.1 t.2.2 * M u.1 u.2.1 u.2.2) •
    (a5 K t.1 (a5 K t.2.1 (a3 K t.2.2 (a5 K u.2.2 (a3 K u.2.1 (a3 K u.1 (O K S)))))) +
     a5 K u.2.2 (a3 K u.2.1 (a3 K u.1 (a5 K t.1 (a5 K t.2.1 (a3 K t.2.2 (O K S)))))))) =
  ((2 : K) * ∑ a, ∑ b, ∑ g, N a b g * M a b g *
    (iS a * iS b * (1 - iS g) + iS g * (1 - iS a) * (1 - iS b))) • O K S := by
  rw [fA N M je jd jf jh jj (O K S)]
  have f : (∑ p, ∑ q, ∑ r, ∑ s, ((∑ g, N p q g * M r s g) - ∑ u, (N q u r * M s u p -
        N p u r * M s u q - N q u s * M r u p + N p u s * M r u q)) •
        a5 K p (a5 K q (a3 K s (a3 K r (O K S))))) =
      ∑ p, ∑ q, ((2 : K) * ((∑ g, N p q g * M p q g) - ∑ u, (N q u p * M q u p +
        N p u q * M p u q)) * (iS p * iS q)) • O K S :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
      by_cases d : p = q
      · subst d
        simp only [ff, smul_zero, sum_const_zero, jf, jg, M1, A0, sub_self, M0, zero_smul]
      rw [← Fintype.sum_prod_type',
        ← sum_subset (subset_univ ({(p, q), (q, p)} : Finset _)) (fun ⟨r, s⟩ _ hn => by
          simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hn; by_cases e : r = s
          · subst e
            have h0 : a3 K r (a3 K r (O K S)) = 0 := by by_cases hr : r ∈ S <;> simp [ag, hr]
            simp only [h0, MZ, smul_zero]
          rw [hJ p q r s d e (by tauto) (by tauto), zero_smul]),
        sum_pair fun h => d (Prod.mk.inj h).1]
      have hQ : a5 K p (a5 K q (a3 K p (a3 K q (O K S)))) =
          -a5 K p (a5 K q (a3 K q (a3 K p (O K S)))) := by
        rw [aP p q, map_neg, map_neg]
      have h2 : a5 K p (a5 K q (a3 K q (a3 K p (O K S)))) =
          (iS p * iS q) • O K S := (c9 d S).trans (by
        congr 1; rw [jc p, jc q]; split_ifs <;> simp only [M0, M2] <;> tauto)
      dsimp only; rw [hQ, smul_neg, h2, SM, SM, ← neg_smul, ← add_smul]; congr 1
      simp only [jg, M1, sub_zero, zero_sub, A0, jd q p, mul_neg,
        SA, sum_sub_distrib, sum_neg_distrib]; ring
  have j : (2 : K) • ∑ a, ∑ c, ∑ g, (N a c g * M a c g) • a5 K g (a3 K g (O K S)) =
      (∑ a, ∑ c, ∑ g, (2 : K) * (N a c g * M a c g * iS g)) • O K S := by
    have h1 : ∀ g, a5 K g (a3 K g (O K S)) = iS g • O K S := fun g => (du g S).trans (by rw [jc g])
    simp_rw [h1, smul_smul, ← sum_smul, smul_smul, mul_sum]
  rw [f, j]; simp only [← sum_smul, ← add_smul]; congr 1
  have k : (∑ p, ∑ q, (∑ u, N q u p * M q u p) * (iS p * iS q)) =
      ∑ a, ∑ b, ∑ g, N a b g * M a b g * (iS a * iS g) := by
    simp only [FS]; exact sum_comm.trans (sum_congr rfl fun a _ => sum_comm.trans
      (sum_congr rfl fun b _ => sum_congr rfl fun g _ => by rw [mul_comm (iS g) (iS a)]))
  have w : (∑ p, ∑ q, (∑ u, N p u q * M p u q) * (iS p * iS q)) =
      ∑ a, ∑ b, ∑ g, N a b g * M a b g * (iS b * iS g) := by
    simp only [FS]
    exact (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun a _ =>
      sum_congr rfl fun b _ => sum_congr rfl fun g _ => by rw [je b a g, jd b a g, neg_mul_neg]))
  have z : ∀ a b g, iS a * iS b * (1 - iS g) + iS g * (1 - iS a) * (1 - iS b) =
      iS a * iS b - iS a * iS g - iS b * iS g + iS g := fun a b g => by
    rw [jc a, jc b, jc g]; split_ifs <;> ring
  have hl : (∑ p, ∑ q, (2 : K) * ((∑ g, N p q g * M p q g) - ∑ u, (N q u p * M q u p +
        N p u q * M p u q)) * (iS p * iS q)) +
      ∑ a, ∑ c, ∑ g, (2 : K) * (N a c g * M a c g * iS g) =
      (2 : K) * ((∑ a, ∑ b, ∑ g, N a b g * M a b g * (iS a * iS b)) -
        (∑ p, ∑ q, (∑ u, N q u p * M q u p) * (iS p * iS q)) -
        (∑ p, ∑ q, (∑ u, N p u q * M p u q) * (iS p * iS q)) +
        ∑ a, ∑ b, ∑ g, N a b g * M a b g * iS g) := by
    simp only [MA, ← FM, ← mul_add]; congr 1
    simp only [← MA, sub_mul, add_mul, FS, SA, sum_sub_distrib]; abel
  rw [hl, k, w]; congr 1; simp_rw [z]; simp only [mul_add, mul_sub, SA, sum_sub_distrib]
private lemma fC {K : Type u} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (M : ι → ι → ι → K) (p : ℕ) (v : a8 K ι) (hv : aw K (p + 1) v = v) :
    let δ : a8 K ι →ₗ[K] a8 K ι :=
      ∑ x, ∑ y ∈ univ.filter (x < ·), ∑ g, M x y g • (a5 K g ∘ₗ a3 K y ∘ₗ a3 K x)
    aw K p (δ v) = δ v := by
  intro δ; rw [dD v]; simp only [map_sum, MS]; refine sum_congr rfl fun S _ => ?_
  by_cases h : S.card = p + 1
  · congr 1
    have k : ∀ (f : ι → a8 K ι →ₗ[K] a8 K ι) (s : Finset ι),
        aw K p ((∑ i ∈ s, f i) (O K S)) = ∑ i ∈ s, aw K p (f i (O K S)) :=
      fun _ _ => by rw [LU, map_sum]
    have q : ∀ (f : ι → a8 K ι →ₗ[K] a8 K ι) (s : Finset ι),
        (∑ i ∈ s, f i) (O K S) = ∑ i ∈ s, f i (O K S) :=
      fun _ _ => LU _ _ _
    dsimp only [δ]; simp_rw [k, q]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun g _ => ?_
    rw [LS, MS]; refine congrArg (M x y g • ·) ?_; dsimp only [LinearMap.comp_apply]
    by_cases a : x ∈ S; swap; · simp [ag, a]
    by_cases b : y ∈ S.erase x; swap; · simp [ag, a, b]
    by_cases j : g ∈ (S.erase x).erase y; · simp [ag, aB, *]
    have r : (insert g ((S.erase x).erase y)).card = p := by
      have c : 0 < (S.erase x).card := card_pos.2 ⟨y, b⟩
      rw [CN j, CE b]; rw [CE a, h] at c ⊢; omega
    simp only [ag, a, b, ↓reduceIte, MS, aB, j]
    refine congrArg (_ • ·) (congrArg (_ • ·) (congrArg (_ • ·) (funext fun U => ?_)))
    by_cases d : U.card = p
    · exact if_pos d
    · exact (if_neg d).trans (if_neg fun e : U = _ => d (e ▸ r)).symm
  · rw [show v S = 0 by simpa [aw, h] using (CF hv S).symm]; simp
private lemma fm {K : Type u} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] (F : ι → ι → a8 K ι) (e : ∀ x y, F y x = F x y) (hd : ∀ x, F x x = 0) :
  ∑ x, ∑ y ∈ univ.filter (x < ·), F x y = (2 : K)⁻¹ • ∑ x, ∑ y, F x y := by
  suffices ∑ x, ∑ y, F x y = (2 : K) • ∑ x, ∑ y ∈ univ.filter (x < ·), F x y by
    rw [this, SM, inv_mul_cancel₀ two_ne_zero, one_smul]
  have d : ∀ x, ∑ y, F x y = (∑ y ∈ univ.filter (x < ·), F x y) +
      ∑ y ∈ univ.filter (· < x), F x y := fun x => by
    rw [← sum_union (DL.2 fun _ a c => lt_asymm (z1.1 a).2 (z1.1 c).2)]
    exact (sum_subset (subset_univ _) fun y _ b => by
      simp only [mem_union, mem_filter, MU, true_and, not_or, not_lt] at b
      rw [LA b.1 b.2, hd]).symm
  simp_rw [d, sum_add_distrib, two_smul, sum_sigma']; congr 1
  exact sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩)
    (fun _ h => mem_sigma.2 ⟨MU _, z1.2 ⟨MU _, (z1.1 (mem_sigma.1 h).2).2⟩⟩)
    (fun _ h => mem_sigma.2 ⟨MU _, z1.2 ⟨MU _, (z1.1 (mem_sigma.1 h).2).2⟩⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun p _ => e p.2 p.1
private lemma fn {ι : Type*} [Fintype ι] (c p : ι → ι → ι → ℚ)
  (hc : ∀ x y z, 0 ≤ c x y z) (a : ∀ x y z, 0 ≤ p x y z) :
  (∑ x, ∑ y, ∑ z, c x y z * p x y z) = 0 ↔ ∀ x y z, c x y z = 0 ∨ p x y z = 0 := by
  rw [sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
    mul_nonneg (hc x y z) (a x y z)]
  simp_rw [sum_eq_zero_iff_of_nonneg fun y _ => sum_nonneg fun z _ =>
      mul_nonneg (hc _ y z) (a _ y z),
    sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hc _ _ z) (a _ _ z),
    mem_univ, forall_true_left, mul_eq_zero]
section SemisimpleKostant2
open LieAlgebra LieModule IsKilling RootPairing
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
private lemma d5 (b : (rootSystem H).Base)
  [LinearOrder (yW (rootSystem H) b)] (e f : yW (rootSystem H) b → L)
  (he : ∀ α, e α ∈ rootSpace H α.1.1 ∧ e α ≠ 0) (hf : ∀ α, f α ∈ rootSpace H (-α.1.1) ∧ f α ≠ 0)
  (hk : ∀ α, yI K L (e α) (f α) = 1) {Nalg : Type*} [LieRing Nalg] [LieAlgebra K Nalg]
  (B : Basis (yW (rootSystem H) b) K Nalg)
  (jz : ∀ x y g, bP B x y g = yI K L ⁅e x, e y⁆ (f g)) :
  ∃ (δ : a8 K (yW (rootSystem H) b) →ₗ[K] a8 K (yW (rootSystem H) b))
    (μ : Finset (yW (rootSystem H) b) → K),
    (∀ p v, aw K (p + 1) v = v → aw K p (δ v) = δ v) ∧
    (∀ S, ap B (δ (O K S)) + δ (ap B (O K S)) = μ S • O K S) ∧
    (∀ S, μ S = 0 ↔ IsAddBiconvex (rootSystem H) b S) ∧
    ∀ S, IsAddBiconvex (rootSystem H) b S → ap B (O K S) = 0 :=
  let P := rootSystem H; let T3 := yW P b × yW P b × yW P b
  let ep := a5 (K := K) (ι := yW P b); let io := a3 (K := K) (ι := yW P b)
  let N (x y g : yW P b) := yI K L ⁅e x, e y⁆ (f g)
  let M (x y g : yW P b) := yI K L ⁅f x, f y⁆ (e g)
  have je : ∀ x y g, N y x g = -N x y g := fun x y _ => by
    dsimp [N]; rw [← lie_skew (e y), map_neg, LN]
  have jf : ∀ x y g, M y x g = -M x y g := fun x y _ => by
    dsimp [M]; rw [← lie_skew (f y), map_neg, LN]
  have jc : ∀ x y g, ¬ IsPosRootSum P b x y g → N x y g = 0 := fun x y g hn =>
    aW H (aX H (he x).1 (he y).1) (hf g).1
      fun z => hn (LX fun t => (add_neg_eq_zero.1 (CF z t)).symm)
  have jm : ∀ x y g, ¬ IsPosRootSum P b x y g → M x y g = 0 := fun x y g hn =>
    aW H (aX H (hf x).1 (hf y).1) (he g).1 fun z => hn
      (LX fun t => by
        have h1 : -(x.1.1 t) + -(y.1.1 t) + g.1.1 t = 0 := CF z t
        rw [← neg_add] at h1; exact (neg_add_eq_zero.1 h1).symm)
  have jd : ∀ r w, io r (io r w) = 0 := fun r w => funext fun U =>
    (mul_eq_zero.1 (show (2 : K) * _ = 0 by
      have h := CF (aP r r w) U; simp at h; linear_combination h)).resolve_left two_ne_zero
  have ⟨δ, hδ, hδ0⟩ : ∃ δ : a8 K (yW P b) →ₗ[K] a8 K (yW P b),
      (∀ p v, aw K (p + 1) v = v → aw K p (δ v) = δ v) ∧ ∀ w, δ w =
        ∑ x, ∑ y ∈ univ.filter (x < ·), ∑ g, M x y g • ep g (io y (io x w)) :=
    ⟨∑ x, ∑ y ∈ univ.filter (x < ·), ∑ g, M x y g • (ep g ∘ₗ io y ∘ₗ io x), fC M,
      fun _ => by simp only [LU, LS, LC]⟩
  have jn : ∀ S, IsAddBiconvex P b S → ap B (O K S) = 0 := fun S hS => by
    simp only [ap, LN, neg_eq_zero, LU, LS, LC, jz]
    refine SZ fun x _ => SZ fun y _ => SZ fun g _ => ?_
    by_cases k : IsPosRootSum P b x y g; swap
    · change N x y g • _ = 0; rw [jc x y g k, zero_smul]
    by_cases hg : g ∈ S; swap; · simp [ag, hg]
    have jg : x ≠ g ∧ y ≠ g := by
      have h1 := b.height_add k; have h2 : 0 < b.height x.1 := x.2
      have h3 : 0 < b.height y.1 := y.2
      exact ⟨fun e => by subst e; omega, fun e => by subst e; omega⟩
    rcases hS.2 x y g k hg with hx | hy
    · by_cases jp : y ∈ S.erase g <;> simp [ag, hg, aB, jp, mem_insert_of_mem (z4.2 ⟨jg.1, hx⟩)]
    · simp [ag, hg, aB, z4.2 ⟨jg.2, hy⟩]
  have jh := fm (K := K) (ι := yW P b)
  let d (t : T3) (w : a8 K (yW P b)) := ep t.1 (ep t.2.1 (io t.2.2 w))
  let j (u : T3) (w : a8 K (yW P b)) := ep u.2.2 (io u.2.1 (io u.1 w))
  have hD : ∀ w, ap B w = -((2 : K)⁻¹) • ∑ t : T3, N t.1 t.2.1 t.2.2 • d t w := fun w => by
    have h0 : ap B w = -(∑ x, ∑ y ∈ univ.filter (x < ·), ∑ g, N x y g • d (x, y, g) w) := by
      dsimp only [ap, d, ep, io]; simp only [LN, LU, LS, LC, jz]; rfl
    rw [h0, neg_smul, neg_inj]
    exact (jh (fun x y => ∑ g, N x y g • d (x, y, g) w) (fun x y => sum_congr rfl fun g _ => by
        dsimp only [d, ep]; rw [je, bf y x, smul_neg, neg_smul, neg_neg])
      fun _ => SZ fun _ _ => by simp [d, ep, ff]).trans
      (congrArg ((2 : K)⁻¹ • ·) ((Fintype.sum_prod_type
        fun t : T3 => N t.1 t.2.1 t.2.2 • d t w).trans
        (sum_congr rfl fun a _ => Fintype.sum_prod_type fun q => N a q.1 q.2 • d (a, q) w)).symm)
  have hE : ∀ w, δ w = (2 : K)⁻¹ • ∑ u : T3, M u.1 u.2.1 u.2.2 • j u w := fun w => by
    rw [hδ0 w]
    exact (jh (fun x y => ∑ g, M x y g • j (x, y, g) w) (fun x y => sum_congr rfl fun g _ => by
        dsimp only [j, io]; rw [jf, aP x y, map_neg, smul_neg, neg_smul, neg_neg])
      fun _ => SZ fun _ _ => by simp [j, io, jd]).trans
      (congrArg ((2 : K)⁻¹ • ·) ((Fintype.sum_prod_type
        fun u : T3 => M u.1 u.2.1 u.2.2 • j u w).trans
        (sum_congr rfl fun a _ => Fintype.sum_prod_type fun q => M a q.1 q.2 • j (a, q) w)).symm)
  let iS (S : Finset (yW P b)) (a : yW P b) : ℚ := if a ∈ S then 1 else 0
  let pS S a b g := iS S a * iS S b * (1 - iS S g) + iS S g * (1 - iS S a) * (1 - iS S b)
  let μ S : K := -((2 : K)⁻¹) * ∑ a, ∑ b, ∑ g, N a b g * M a b g * (pS S a b g : K)
  (by
  refine ⟨δ, μ, hδ, fun S => ?_, fun S => ?_, jn⟩
  · let v := O K S
    let cf (t u : T3) : K := N t.1 t.2.1 t.2.2 * M u.1 u.2.1 u.2.2
    have h4 : (-(4 : K)) • (ap B (δ v) + δ (ap B v)) =
        ∑ t : T3, ∑ u : T3, cf t u • (d t (j u v) + j u (d t v)) := by
      have jq : ∀ a b : K, (-(4 : K)) * (-((2 : K)⁻¹) * (a * ((2 : K)⁻¹ * b))) = a * b :=
        fun _ _ => by ring
      have jr : ∀ a b : K, (-(4 : K)) * ((2 : K)⁻¹ * (b * (-((2 : K)⁻¹) * a))) = a * b :=
        fun _ _ => by ring
      have js : ∀ t : T3, ∀ (s : Finset T3) (g : T3 → a8 K (yW P b)),
          d t (∑ u ∈ s, g u) = ∑ u ∈ s, d t (g u) := fun _ _ _ => by simp only [d, map_sum]
      have jt : ∀ u : T3, ∀ (s : Finset T3) (g : T3 → a8 K (yW P b)),
          j u (∑ t ∈ s, g t) = ∑ t ∈ s, j u (g t) := fun _ _ _ => by simp only [j, map_sum]
      have ju : ∀ (t : T3) (r : K) w, d t (r • w) = r • d t w := fun _ _ _ => by simp [d]
      have jv : ∀ (u : T3) (r : K) w, j u (r • w) = r • j u w := fun _ _ _ => by simp [j]
      rw [smul_add, hD (δ v), hE v, hE (ap B v), hD v, smul_sum, smul_sum]
      simp only [js, ju, jt, jv, smul_sum, smul_smul, jq, jr]
      conv_lhs => arg 2; rw [sum_comm]
      simp_rw [← sum_add_distrib, ← smul_add, cf]
    have jw : ∀ a c g h, g ≠ h → N a c g * M a c h = 0 := fun a c g h hn => by
      by_cases k : IsPosRootSum P b a c g
      · rw [jm a c h fun h' => hn (SX (P.root.injective (k.trans h'.symm))), M0]
      · rw [jc a c g k, M1]
    have jx : ∀ x u, N x u x = 0 := fun x u => jc x u x fun k => by
      have h1 := b.height_add k; have h2 : 0 < b.height u.1 := u.2; omega
    have jj := h4.trans (fP (K := K) (ι := yW P b) N M je jf
      (fun _ _ => by simp [N]) (fun _ _ => by simp [M]) jw jx
      (fun p q r s _ _ h1 h2 => dv H b e f he hf hk p q r s
        (fun h => h1 ⟨h.1.symm, h.2.symm⟩) (fun h => h2 ⟨h.2.symm, h.1.symm⟩))
      (fun a => (iS S a : K)) S (fun a => by dsimp only [iS]; split_ifs <;> norm_cast))
    have jy : ∀ a c g, (iS S a : K) * iS S c * (1 - iS S g) +
        iS S g * (1 - iS S a) * (1 - iS S c) = (pS S a c g : K) := fun _ _ _ => by
      simp only [pS]; push_cast; rfl
    simp_rw [jy] at jj; have hm := congrArg ((-(4 : K))⁻¹ • ·) jj
    rw [SM, inv_mul_cancel₀ (by norm_num), one_smul, SM] at hm
    rw [hm]; congr 1; simp only [μ]; ring
  · have hr : ∀ a c g, ∃ q : ℚ, 0 ≤ q ∧ (IsPosRootSum P b a c g → 0 < q) ∧
        -(N a c g * M a c g) = (q : K) := fun a c g =>
      @dite _ (IsPosRootSum P b a c g) (Classical.propDecidable _)
        (fun k => let ⟨q, hq, e⟩ := d9 H b e f he hf hk k
          ⟨q, hq.le, fun _ => hq, e⟩)
        fun k => ⟨0, le_rfl, fun h => (k h).elim, by simp [jc a c g k]⟩
    let cq (a c g : yW P b) : ℚ := (hr a c g).choose
    have sp : ∀ a c g, 0 ≤ cq a c g ∧ (IsPosRootSum P b a c g → 0 < cq a c g) ∧
        -(N a c g * M a c g) = (cq a c g : K) := fun a c g => (hr a c g).choose_spec
    have hp : ∀ a c g, 0 ≤ pS S a c g ∧ (pS S a c g = 0 ↔
        (a ∈ S → c ∈ S → g ∈ S) ∧ (g ∈ S → a ∈ S ∨ c ∈ S)) := fun a c g => by
      dsimp only [pS, iS]; by_cases ha : a ∈ S <;> by_cases hc : c ∈ S <;> by_cases hg : g ∈ S <;>
        simp only [ha, hc, hg, ↓reduceIte, imp_self, IsEmpty.forall_iff, forall_const, or_true,
          true_or, or_self] <;> norm_num
    rw [show μ S = (((2 : ℚ)⁻¹ * ∑ a, ∑ c, ∑ g, cq a c g * pS S a c g : ℚ) : K) by
        dsimp only [μ]; rw [neg_mul, neg_mul_eq_mul_neg]; push_cast; congr 1
        simp only [← sum_neg_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun g _ => by
          rw [← neg_mul, (sp a c g).2.2],
      Rat.cast_eq_zero, mul_eq_zero, or_iff_right (by norm_num : (2 : ℚ)⁻¹ ≠ 0),
      fn cq (pS S) (fun a c g => (sp a c g).1) (fun a c g => (hp a c g).1)]
    exact ⟨fun h => ⟨fun a c g s =>
          ((hp a c g).2.1 ((h a c g).resolve_left ((sp a c g).2.1 s).ne')).1,
        fun a c g s => ((hp a c g).2.1 ((h a c g).resolve_left ((sp a c g).2.1 s).ne')).2⟩,
      fun h a c g => by
        by_cases s : IsPosRootSum P b a c g
        · exact inr ((hp a c g).2.2 ⟨h.1 a c g s, h.2 a c g s⟩)
        · exact inl (Rat.cast_eq_zero.1 (by rw [← (sp a c g).2.2, jc a c g s, M1, neg_zero]))⟩)

theorem semisimple_cohomology_iso_inversionAlgebra (b : (rootSystem H).Base)
    [LinearOrder (PosRoot (rootSystem H) b)] :
    Nonempty (GradedAlgEquiv K (inversionDeg K (rootSystem H) b)
      (cohomologyDeg K (maxNilpotent H b))) := by
  classical
  let P := rootSystem H; obtain ⟨e, f, he, hf, hk⟩ := dz H b; let B := dN H b e f he hf hk
  have jd : ∀ x y g : PosRoot P b, bP B x y g = killingForm K L ⁅e x, e y⁆ (f g) := fun x y g => by
      have hB : ∀ z, (B z : L) = e z := fun _ => by simp [B, dN]
      have hv := congrArg Subtype.val (B.sum_repr ⁅B x, B y⁆).symm
      rw [AddSubmonoidClass.coe_finsetSum] at hv; change bP B x y g = _
      have je : ⁅e x, e y⁆ = ∑ z : PosRoot P b, bP B x y z • e z :=
        (show ⁅e x, e y⁆ = (⁅B x, B y⁆ : L) by rw [← hB x, ← hB y]; rfl).trans
          (hv.trans (sum_congr rfl fun z _ => by rw [← hB z]; rfl))
      rw [je]; simp only [map_sum, MS, LU, LS, smul_eq_mul]; rw [sum_eq_single g (fun z _ hn => by
        rw [aW H (he z).1 (hf g).1 fun hz => hn (SX (SX
          (Weight.ext fun t => add_neg_eq_zero.1 (CF hz t)))), M0]) (by simp),
        hk g, M2]
  obtain ⟨δ, μ, hδ, jg, jh, jj⟩ := d5 H b e f he hf hk B jd; have d := aC P b
  obtain ⟨eqv, j, h1, jm⟩ := dy B (weylInvSet P b) d 1
    ((aV P b 1).2 rfl) δ hδ μ jg (fun S => (jh S).trans
      ((zA P b S).trans ⟨fun ⟨w, h, _⟩ => ⟨w, h⟩,
        fun ⟨w, h⟩ => ⟨w, h, fun _ h' => d (h'.trans h.symm)⟩⟩))
    fun w => jj _ (aA P b w)
  let ae : zC K P b ≃ₐ[K] yF K (maxNilpotent H b) :=
    AlgEquiv.ofLinearEquiv eqv (by change eqv (invBasis K P b 1) = 1; rwa [ce]) jm
  have hz := zW (M := maxNilpotent H b) (fun w => (weylInvSet P b w).card) eqv
    fun w => (j w).elim fun c e => ⟨cohomologyMk ⟨_, c⟩, e⟩
  exact ⟨⟨ae, fun p a => ⟨(hz p a).mp, (hz p a).mpr⟩⟩⟩

theorem splitSemisimple_cohomology_structure {L' : Type v} [LieRing L'] [LieAlgebra K L']
    [FiniteDimensional K L'] [LieAlgebra.IsSemisimple K L'] (H' : LieSubalgebra K L')
    [H'.IsCartanSubalgebra] [LieModule.IsTriangularizable K H' L'] (b : (rootSystem H').Base)
    [LinearOrder (PosRoot (rootSystem H') b)] :
    Nonempty (GradedAlgEquiv K (inversionDeg K (rootSystem H') b)
      (cohomologyDeg K (maxNilpotent H' b))) ∧
    finrank K (CohomologyAlgebra K (maxNilpotent H' b)) = Fintype.card (rootSystem H').weylGroup ∧
    ∀ p : ℕ, finrank K (LieCohomology K (maxNilpotent H' b) p) =
      (@Finset.filter (rootSystem H').weylGroup
        (fun w => (weylInvSet (rootSystem H') b w).card = p)
        (fun _ => Classical.propDecidable _) univ).card := by
  classical
  obtain ⟨e⟩ := semisimple_cohomology_iso_inversionAlgebra H' b
  refine ⟨⟨e⟩, e.toAlgEquiv.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_pi (R := K)),
    fun p => ?_⟩
  let S := univ.filter fun w => (weylInvSet (rootSystem H') b w).card = p
  have a : finrank K (cohomologyDeg K (maxNilpotent H' b) p) =
      finrank K (zN K (maxNilpotent H' b) p) :=
    (LinearEquiv.ofInjective (cohomologyOf K (maxNilpotent H' b) p) fun _ _ h =>
      DirectSum.of_injective (β := zN K (maxNilpotent H' b)) (i := p) h).symm.finrank_eq
  let d : inversionDeg K (rootSystem H') b p ≃ₗ[K] cohomologyDeg K (maxNilpotent H' b) p :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨e.toAlgEquiv x.1, (e.map_mem_deg p x.1).1 x.2⟩
        map_add' := fun x y => SX (MD e.toAlgEquiv x.1 y.1)
        map_smul' := fun c x => SX (e.toAlgEquiv.toLinearMap.map_smul c x.1) }
      ⟨fun _ _ h => SX (e.toAlgEquiv.injective (congrArg Subtype.val h)),
       fun y => ⟨⟨e.toAlgEquiv.symm y.1, (e.map_mem_deg p _).2
         (by change e.toAlgEquiv _ ∈ _; rw [e.toAlgEquiv.apply_symm_apply]; exact y.2)⟩,
         SX (e.toAlgEquiv.apply_symm_apply _)⟩⟩
  let f : inversionDeg K (rootSystem H') b p ≃ₗ[K] (S → K) :=
    { toFun := fun x w => x.1 w.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun w => if h : w ∈ S then g ⟨w, h⟩ else 0,
        fun w j => dif_neg (c := w ∈ S) fun m => j (z1.1 m).2⟩
      left_inv := fun x => SX <| funext fun w => by
        by_cases h : w ∈ S; · simp [h]
        exact (dif_neg h).trans (x.2 w fun c => h (z1.2 ⟨MU _, c⟩)).symm
      right_inv := fun g => funext fun ⟨_, h⟩ => by simp [h] }
  rw [← a, ← d.finrank_eq, f.finrank_eq, Module.finrank_pi, Fintype.card_coe]; convert rfl
end SemisimpleKostant2
end RootAndKostant
section SectionP3
open Finset LieRing LieAlgebra
private lemma fp {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] {x : α} (h : x ∈
  univ.filter p) : p x := (mem_filter.1 h).2
private lemma ee {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] {x : α} (h : p x) : x ∈
  univ.filter p := mem_filter.2 ⟨MU x, h⟩
private lemma j5 {r x y : ℕ} (hy : y ≤ r) : ({i : Fin r | x ≤ i.1 ∧ i.1 < y} : Finset _).card = y
  - x := Nat.card_Ico x y ▸ card_bij (fun i _ => i.1) (fun _ h => mem_Ico.2 (mem_filter.1 h).2)
  (fun _ _ _ _ => FX) fun m h => ⟨⟨m, (mem_Ico.1 h).2.trans_le hy⟩, ee (mem_Ico.1 h), rfl⟩
section SemisimpleCorollaries
open RootPairing
section FlipAux
variable {ι' S A B : Type*} [Finite ι'] [CommRing S] [CharZero S] [IsDomain S] [AddCommGroup A]
  [Module S A] [Module.IsTorsionFree S A] [AddCommGroup B] [Module S B] [Module.IsTorsionFree S B]
  (Q : RootPairing ι' S A B) [Q.IsCrystallographic] [Q.IsReduced] (c : Q.Base)
private lemma j4 (k : ι') (g : c.IsPos k) : c.flip.IsPos k := by
  generalize hn : (c.height k).natAbs = n; induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    obtain ⟨j, b, f⟩ := g.exists_mem_support_pos_pairingIn
    by_cases e : k = j; · exact e ▸ c.flip.isPos_of_mem_support b
    rw [Q.zero_lt_pairingIn_iff'] at f; have a := g.reflectionPerm b e
    have d := c.height_add_zsmul (k := Q.reflectionPerm j k) (by
      simp [Q.root_reflectionPerm, Q.reflection_apply_root' ℤ, sub_eq_add_neg] : _ = Q.root k +
        (-Q.pairingIn ℤ k j) • Q.root j)
    rw [Base.height_one_of_mem_support b, smul_eq_mul, M2] at d
    have : 0 < c.height k := g; have : 0 < c.height _ := a
    simpa using (ih _ (by omega) _ a rfl).reflectionPerm (b : j ∈ c.flip.support) fun q =>
      aa c (c.isPos_of_mem_support b) ((Q.reflectionPerm_self j k ▸
        congrArg (Q.reflectionPerm j) q) ▸ g)
lemma cF (i : ι') : c.flip.IsPos i ↔ c.IsPos i := ⟨j4 Q.flip c.flip i, j4 Q c i⟩
end FlipAux
private noncomputable def j6 {ι' S A B : Type*} [CommRing S] [yD A] [Module S A]
  [yD B] [Module S B] (Q : RootPairing ι' S A B) [Q.IsRootSystem] : Q.weylGroup ≃*
  Q.weylGroupToPerm.range := .ofBijective Q.weylGroupToPerm.rangeRestrict ⟨fun _ _ h =>
  bh Q (congrArg Subtype.val h), fun ⟨_, x, h⟩ => ⟨x, SX h⟩⟩
variable {K : Type u} [Field K] {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M]
section Flip
variable [Module.IsTorsionFree R M] [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N] (P :
  RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
def posRootFlipEquiv : PosRoot P b ≃ PosRoot P.flip b.flip := ⟨fun α => ⟨α.1, (cF P
  b α.1).2 α.2⟩, fun α => ⟨α.1, (cF P b α.1).1 α.2⟩, fun _ => rfl, fun _ => rfl⟩
open scoped Classical in
theorem inversionAlgebra_flip_iso [LinearOrder (PosRoot P b)] [LinearOrder (PosRoot P.flip b.flip)]
  (hord : ∀ α β : PosRoot P b, posRootFlipEquiv P b α < posRootFlipEquiv P b β ↔ α < β) : Nonempty
  (GradedAlgEquiv K (inversionDeg K P b) (inversionDeg K P.flip b.flip)) :=
  let d := (j6 P).trans <| (MulEquiv.subgroupCongr <| by
    rw [P.range_weylGroupToPerm, P.flip.range_weylGroupToPerm]; rfl).trans (j6 P.flip).symm
  let f := posRootFlipEquiv P b; let eR := f.toEmbedding
  have g (w) : weylInvSet P.flip b.flip (d w) = (weylInvSet P b w).map eR := ext fun β => by
    simp only [eR, av, mem_map, Equiv.coe_toEmbedding, ← map_inv d, show
      P.flip.weylGroupToPerm (d w⁻¹) = P.weylGroupToPerm w⁻¹ from Subtype.ext_iff.1 ((j6
      P.flip).apply_symm_apply _), cF]
    exact ⟨fun h => ⟨f.symm β, h, f.apply_symm_apply β⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  have k (S T) : shuffleSign (S.map eR) (T.map eR) = shuffleSign S T := by
    simp only [shuffleSign, shuffleInv, card_filter, sum_product, sum_map, eR,
      Equiv.coe_toEmbedding, f, hord]
  (by
  refine ⟨⟨.ofLinearEquiv (LinearEquiv.funCongrLeft K K d.symm)
    (funext fun w => by
      change invBasis K P b 1 _ = invBasis K P.flip b.flip 1 w; simp [invBasis, spBasis])
    fun x y => funext fun w => by
      obtain ⟨w, rfl⟩ := d.surjective w; change (x * y) (d.symm (d w)) = _; rw [d.symm_apply_apply]
      exact Fintype.sum_equiv d.toEquiv _ _ fun u => Fintype.sum_equiv d.toEquiv _ _ fun v => by
        have c (z) : d.toEquiv z = d z := rfl
        change (if _ then _ else 0) = if _ then x (d.symm _) * y (d.symm _) * _ else 0
        simp only [c, g, disjoint_map, ← map_union, map_inj, k, d.symm_apply_apply],
    fun p a => ⟨fun j w h => j (d.symm w) (by rwa [← card_map eR, ← g, d.apply_symm_apply]),
      fun j w h => d.symm_apply_apply w ▸ j (d w) (by rwa [g, card_map])⟩⟩⟩)
end Flip
variable [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
noncomputable def longestWeyl : P.weylGroup := ((isAddBiconvex_iff_existsUnique_weylInvSet P b
  univ).mp ⟨fun _ _ _ _ _ _ => mem_univ _, fun _ _ _ _ _ => .inl (mem_univ _)⟩).choose
theorem weylInvSet_longestWeyl : weylInvSet P b (longestWeyl P b) = Finset.univ :=
  ((zA P b univ).1 ⟨fun _ _ _ _ _ _ => mem_univ _, fun _ _ _
  _ _ => .inl (mem_univ _)⟩).choose_spec.1
theorem weylInvSet_mul_longestWeyl [DecidableEq (PosRoot P b)] (w : P.weylGroup) : weylInvSet P b (w
  * longestWeyl P b) = Finset.univ \ weylInvSet P b w :=
  have a {i} (h : b.IsPos i) := (av P b _ ⟨i, h⟩).1 (weylInvSet_longestWeyl P b ▸ MU _)
  have c {j} (h : ¬ b.IsPos j) : b.IsPos (P.reflectionPerm j j) := show 0 < b.height _ by
      have : b.height (P.reflectionPerm j j) = -b.height j := b.height_reflectionPerm_self j
      have := b.height_ne_zero j; have : ¬ 0 < b.height j := h; omega
  (by
  ext α; simp only [av, mem_sdiff, MU, true_and, not_not, mul_inv_rev, ML,
    Perm.mul_apply]; refine ⟨fun h => not_not.1 fun k => a (c k) ?_, a⟩
  set u := P.weylGroupToPerm w⁻¹ α.1; set g := P.weylGroupToPerm (longestWeyl P b)⁻¹
  exact (show g (P.reflectionPerm u u) = P.reflectionPerm (g u) (g u) from P.root.injective <| by
    rw [← WR P, RP P, RS P, smul_neg, RP P, RS P, WR P]).symm ▸ c h)
private lemma j7 [LinearOrder (yW P b)] (a : zC K P b) : a = ∑ w, a w •
  invBasis K P b w := @b5 K _ _ _ (Classical.typeDecidableEq _) a
private lemma j0 [LinearOrder (yW P b)] {c : K} (hc : c ≠ 0) (w : P.weylGroup) : (c •
  invBasis K P b w) w ≠ 0 := by
  change c * _ ≠ 0; rwa [show invBasis K P b w w = 1 from if_pos rfl, M2]
private lemma j8 [LinearOrder (yW P b)] {u v w : P.weylGroup} (d : Disjoint (weylInvSet P b
  u) (weylInvSet P b v)) (e : weylInvSet P b u ∪ weylInvSet P b v = weylInvSet P b w) : invBasis K P
  b w = (shuffleSign (weylInvSet P b u) (weylInvSet P b v) : K) • (invBasis K P b u * invBasis K P b
  v)
  := by rw [invBasis_mul_eq u v w d e, SM, ← CM, au]; simp
private lemma j3 {S : Finset (yW P b)} (h : IsAddBiconvex P b S) : ∃ w, weylInvSet P b w = S
  := ((zA P b S).1 h).exists
private lemma hK {w : P.weylGroup} : weylInvSet P b w = ∅ ↔ w = 1 := by
  classical exact aV P b w
theorem inversionAlgebra_poincareDuality [LinearOrder (PosRoot P b)] : (∀ u v : P.weylGroup,
  (invBasis K P b u * invBasis K P b v) (longestWeyl P b) ≠ 0 ↔ v = u * longestWeyl P b) ∧ (∀ u :
  P.weylGroup, invBasis K P b u * invBasis K P b (u * longestWeyl P b) = (shuffleSign (weylInvSet P
  b u) (Finset.univ \ weylInvSet P b u) : K) • invBasis K P b (longestWeyl P b)) ∧ (∀ (p : ℕ) (x :
  InversionAlgebra K P b), x ∈ inversionDeg K P b p → x ≠ 0 → ∃ y ∈ inversionDeg K P b (Fintype.card
  (PosRoot P b) - p), (x * y) (longestWeyl P b) ≠ 0) := by classical
  set o := longestWeyl P b; have a := weylInvSet_mul_longestWeyl P b
  let I := weylInvSet P b; let B := invBasis K P b
  have g (u) : B u * B (u * o) = (shuffleSign (I u) (univ \ I u) : K) • B o := by
    rw [invBasis_mul_eq u _ o (a u ▸ disjoint_sdiff_self_right)
      (by simp [a, weylInvSet_longestWeyl, o]), a]
  have f (u v) : (B u * B v) o ≠ 0 ↔ v = u * o := ⟨fun h =>
    if c : Disjoint (I u) (I v) ∧ ∃ w, I u ∪ I v = I w then by
      obtain ⟨d, w, e⟩ := c; rw [invBasis_mul_eq u v w d e] at h
      rw [show w = o from not_not.1 fun n => h (by
        change _ * _ = 0; simp [b9 (Ne.symm n)]),
        show I o = univ from weylInvSet_longestWeyl P b] at e
      exact aC P b <| by rw [a, ← e, union_sdiff_cancel_left d]
    else (h (CF (invBasis_mul_eq_zero u v c) _)).elim,
    fun e => e ▸ g u ▸ j0 P b (by simp [shuffleSign]) _⟩
  refine ⟨f, g, fun p x k q => ?_⟩; obtain ⟨u, j⟩ := Function.ne_iff.1 q
  refine ⟨B (u * o), fun _ r => b9 fun e => r <| by
    rw [e, a, card_sdiff_of_subset (subset_univ _), card_univ, not_not.1 (mt (k u) j)], ?_⟩
  rw [show x * B (u * o) = ∑ w, x w • (B w * B (u * o)) by
    simpa only [B, FS, smul_mul_assoc] using congrArg (· * B (u * o)) (j7 P b x)]
  exact (Finset.sum_apply ..).trans_ne <| (sum_eq_single u (fun w _ h => mul_eq_zero_of_right _ <|
    not_not.1 <| mt (f w _).1 (h <| mul_right_cancel ·.symm)) (by simp)).trans_ne <|
    mul_ne_zero j ((f u _).2 rfl)
noncomputable def inversionAugIdeal [LinearOrder (PosRoot P b)] :
    Submodule K (InversionAlgebra K P b) where
  carrier := {a | a 1 = 0}
  add_mem' hx hy := add_zero (0 : K) ▸ congrArg₂ (· + ·) hx hy
  zero_mem' := rfl
  smul_mem' c {_} hx := mul_zero c ▸ congrArg (c * ·) hx
open scoped Classical in
theorem inversionAlgebra_flag_vanishing [LinearOrder (PosRoot P b)] : (∀ w : P.weylGroup, w ≠ 1 →
  invBasis K P b w * invBasis K P b w = 0) ∧ (∀ (m : ℕ) (w : Fin m → P.weylGroup), (List.ofFn (fun i
  => invBasis K P b (w i))).prod ≠ 0 ↔ ∀ i j : Fin m, i < j → invBasis K P b (w i) * invBasis K P b
  (w j) ≠ 0) :=
  let I := weylInvSet P b; let B := invBasis K P b; have r := aA P b
  have h2 {u v} : B u * B v ≠ 0 ↔ Disjoint (I u) (I v) ∧ IsAddBiconvex P b (I u ∪ I v) :=
    ⟨fun h => not_not.1 fun n => h <| invBasis_mul_eq_zero u v fun ⟨d, z, e⟩ =>
      n ⟨d, e.symm ▸ r z⟩, fun ⟨d, hb⟩ => let ⟨z, e⟩ := j3 P b hb
      invBasis_mul_eq (K := K) u v z d e.symm ▸ (j0 P b (by simp [shuffleSign]) z <| CF · z)⟩
  have cm (u v) : ∃ c : K, B v * B u = c • (B u * B v) :=
    if c : Disjoint (I u) (I v) ∧ ∃ z, I u ∪ I v = I z then let ⟨d, z, e⟩ := c
      ⟨_, by rw [invBasis_mul_eq v u z d.symm ((union_comm ..).trans e),
        j8 P b (u := u) (v := v) d e, SM]⟩
    else ⟨0, by rw [invBasis_mul_eq_zero v u fun ⟨d, z, e⟩ =>
      c ⟨d.symm, z, (union_comm ..).trans e⟩, zero_smul]⟩
  have fw (l : List P.weylGroup) (hn : (l.map B).prod ≠ 0) : l.Pairwise (B · * B · ≠ 0) := by
    induction l with | nil => exact .nil | cons u l ih =>
      rw [List.map_cons, List.prod_cons] at hn
      refine List.pairwise_cons.2 ⟨fun v hv h0 => hn ?_, ih (right_ne_zero_of_mul hn)⟩
      clear ih hn; induction l with | nil => cases hv | cons x xs ix =>
        obtain ⟨c, f⟩ := cm x u; rw [List.map_cons, List.prod_cons, ← MA]
        exact (List.mem_cons.1 hv).elim (fun e => by rw [← e, h0, M1]) fun h => by
          rw [f, smul_mul_assoc, MA, ix h, M0, smul_zero]
  have bw {m} (w : Fin m → _) (hp : ∀ i j, i < j → B (w i) * B (w j) ≠ 0) :
      ∃ z, ∃ c : K, c ≠ 0 ∧ I z = univ.biUnion (I <| w ·) ∧ (List.ofFn (B <| w ·)).prod = c • B z :=
    by induction m with
    | zero => exact ⟨1, 1, one_ne_zero, by simp [I, (hK P b).2 rfl], by simp; rfl⟩
    | succ m ih =>
      obtain ⟨z, c, f, hz, he⟩ := ih (w ·.succ) fun _ _ h => hp _ _ (Fin.succ_lt_succ_iff.2 h)
      have hd : Disjoint (I (w 0)) (I z) := by
        rw [hz, disjoint_biUnion_right]; exact fun t _ => (h2.1 (hp 0 t.succ t.succ_pos)).1
      have hu : I (w 0) ∪ I z = univ.biUnion (I <| w ·) := by ext; simp [hz, Fin.exists_fin_succ]
      obtain ⟨z', e⟩ := j3 P b (S := I (w 0) ∪ I z) <| hu.symm ▸ ⟨fun α β γ s a d => by
        simp only [mem_biUnion, MU, true_and] at a d ⊢; obtain ⟨i, a⟩ := a; obtain ⟨j, d⟩ := d
        have pr {p q} (l : p < q) (x y) : ∃ k, γ ∈ I (w k) :=
          (z2.1 ((h2.1 (hp p q l)).2.1 α β γ s x y)).elim (⟨p, ·⟩) (⟨q, ·⟩)
        rcases lt_trichotomy i j with l | rfl | l
        exacts [pr l (mem_union_left _ a) (mem_union_right _ d), ⟨i, (r _).1 α β γ s a d⟩,
          pr l (mem_union_right _ a) (mem_union_left _ d)], fun α β γ s g => by
        simp only [mem_biUnion, MU, true_and] at g ⊢; obtain ⟨i, g⟩ := g
        exact ((r _).2 α β γ s g).imp (⟨i, ·⟩) (⟨i, ·⟩)⟩
      exact ⟨z', c * shuffleSign (I (w 0)) (I z), mul_ne_zero f (by simp [shuffleSign]), e.trans
        hu, by rw [List.ofFn_succ, List.prod_cons, he, mul_smul_comm, invBasis_mul_eq _ _ z' hd
          e.symm, SM]⟩
  ⟨fun _ h => invBasis_mul_eq_zero _ _ fun ⟨d, _⟩ => h ((hK P b).1 (disjoint_self.1 d)),
    fun m w => ⟨fun h => List.pairwise_ofFn.1 (fw _ (by rwa [List.map_ofFn])), fun hp =>
      let ⟨z, c, f, _, e⟩ := bw w hp; fun h0 => j0 P b f z (CF (e.symm.trans h0) z)⟩⟩
theorem inversionAlgebra_cupLength_eq_rank [LinearOrder (PosRoot P b)] : (∀ f : Fin (b.support.card
  + 1) → InversionAlgebra K P b, (∀ i, f i ∈ inversionAugIdeal P b) → (List.ofFn f).prod = 0) ∧ (∃ w
  : Fin b.support.card → P.weylGroup, (∀ i, w i ≠ 1) ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (List.ofFn (fun i
  => invBasis K P b (w i))).prod = (ε : K) • invBasis K P b (longestWeyl P b)) := by classical
  set r := b.support.card; let I := weylInvSet P b; let B := invBasis K P b
  refine ⟨fun f hf => ?_, ?_⟩
  · have hm (k) (L : _ →ₗ[K] InversionAlgebra K P b) (g : Fin k → InversionAlgebra K P b)
        (hg : ∀ i, g i 1 = 0)
        (hz : ∀ w : Fin k → _, (∀ i, w i ≠ 1) → L (List.ofFn (B <| w ·)).prod = 0) :
        L (List.ofFn g).prod = 0 := by induction k generalizing L with
      | zero => exact hz Fin.elim0 fun i => i.elim0
      | succ k ih =>
        rw [List.ofFn_succ, List.prod_cons, j7 P b (g 0)]
        simp only [FS, smul_mul_assoc, map_sum, MS]
        exact SZ fun u _ => if hu : u = 1 then by rw [hu, hg 0, zero_smul] else
          (congrArg (g 0 u • ·) <| ih (L.comp (.mulLeft K (B u))) (g ·.succ) (hg ·.succ) fun w hw =>
            by simpa [List.ofFn_succ] using hz (Fin.cases u w) (Fin.cases hu hw)).trans
            (smul_zero _)
    refine hm _ .id f hf fun w hw => not_not.1 fun hn => ?_
    choose s hs using fun i => b7 P b (aA P b
      _) (nonempty_iff_ne_empty.2 (mt (hK P b).1 (hw i)))
    obtain ⟨i, j, jc, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => (⟨(s i).1, (hs i).2⟩ : b.support)) (by simp [Fintype.card_coe, r])
    have m2 : s i ∈ I (w j) := (SX (congrArg (·.1) e) : s i = s j) ▸ (hs j).1
    have kl {p q} (l : p < q) (a : s i ∈ I (w p)) (c : s i ∈ I (w q)) :=
      ((inversionAlgebra_flag_vanishing P b).2 _ w).1 hn p q l (invBasis_mul_eq_zero _ _ fun h =>
        DL.1 h.1 a c)
    exact (LG jc).elim (kl · (hs i).1 m2) (kl · m2 (hs i).1)
  · let d : Fin r ≃ b.support := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let y := b.toWeightBasisInt; let t (α : PosRoot P b) := y.repr (P.rootSpanMem ℤ α.1)
    have nn (α j) : 0 ≤ t α j := by
      obtain ⟨f, _, hp | hn, hr⟩ := b.exists_root_eq_sum_int α.1
      · have e : P.rootSpanMem ℤ α.1 = ∑ s : b.support, f s.1 • y s := SX <| by
          rw [AddSubmonoidClass.coe_finsetSum]
          simp_rw [y, SetLike.val_smul, b.coe_toWeightBasisInt_apply]
          exact hr.trans (sum_attach b.support fun k => f k • P.root k).symm
        dsimp only [t]; rw [e, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        simpa [y.repr_self, Finsupp.single_apply] using hp.le j.1
      · exact ((b.height_eq_sum hr ▸ sum_nonpos fun k _ => hn.le k).not_gt
          (α.2 : 0 < b.height α.1)).elim
    have ha {α β γ} (s : IsPosRootSum P b α β γ) (j) : t γ j = t α j + t β j :=
      DFunLike.congr_fun ((congrArg y.repr (SX (s : P.root _ = _) : P.rootSpanMem ℤ γ.1 =
        P.rootSpanMem ℤ α.1 + P.rootSpanMem ℤ β.1)).trans (MD ..)) j
    let x (k) : Finset (PosRoot P b) := {α | ∀ m : Fin r, k ≤ m.1 → t α (d m) = 0}
    have zf {α β γ k} (s : IsPosRootSum P b α β γ) (g : γ ∈ x k) : α ∈ x k ∧ β ∈ x k := by
      have p (m) (l : k ≤ m.1) : t α (d m) = 0 ∧ t β (d m) = 0 := by
        have := nn α (d m); have := nn β (d m); have := ha s (d m); have := fp g m l; omega
      exact ⟨ee fun m l => (p m l).1, ee fun m l => (p m l).2⟩
    have pb (k) : IsAddBiconvex P b (x k) := ⟨fun _ _ _ s a c => ee fun m l => by
      simp [ha s, fp a m l, fp c m l], fun _ _ _ s g => .inl (zf s g).1⟩
    choose w hw using fun i : Fin r => j3 P b (S := x (i.1 + 1) \ x i.1) ⟨fun _ _ _ s a c =>
      mem_sdiff.2 ⟨(pb _).1 _ _ _ s (mem_sdiff.1 a).1 (mem_sdiff.1 c).1, fun h =>
        (mem_sdiff.1 a).2 (zf s h).1⟩, fun α _ _ s g => let ⟨g1, g2⟩ := mem_sdiff.1 g
        if h : α ∈ x i.1 then .inr (mem_sdiff.2 ⟨(zf s g1).2, g2 ∘ (pb _).1 _ _ _ s h⟩)
        else .inl (mem_sdiff.2 ⟨(zf s g1).1, h⟩)⟩
    have w1 (i) : w i ≠ 1 := fun h1 => by
      let β : PosRoot P b := ⟨(d i).1, b.isPos_of_mem_support (d i).2⟩
      have hc : t β = .single (d i) 1 := (congrArg y.repr (SX
        (b.coe_toWeightBasisInt_apply _).symm)).trans (y.repr_self _)
      exact notMem_empty β <| (hK P b).2 h1 ▸ (hw i).symm ▸ mem_sdiff.2 ⟨ee fun m hm => by
        simp [hc, Fin.ne_of_val_ne (by omega : m.1 ≠ i.1)],
        fun h => by simpa [hc] using (z1.1 h).2 i le_rfl⟩
    have pr (k) (hk : k ≤ r) : ∃ u, I u = x k ∧ ∃ ε : ℤ, ε * ε = 1 ∧ (List.ofFn fun i : Fin k => B
      (w ⟨i.1, i.2.trans_le hk⟩)).prod = (ε : K) • B u := by
      induction k with
      | zero => exact ⟨1, ((hK P b).2 rfl).trans (filter_eq_empty_iff.2 fun α _ h => P.ne_zero
          α.1 <| Subtype.ext_iff.1 (y.repr.injective <| Finsupp.ext fun j => by
            simpa [t] using h (d.symm j) (Nat.zero_le _) : P.rootSpanMem ℤ _ = 0)).symm, 1, rfl,
          by simp; rfl⟩
      | succ k ih =>
        obtain ⟨u, hu, ε, hε, e⟩ := ih (Nat.le_of_succ_le hk); obtain ⟨u', z⟩ := j3 P b (pb _)
        exact ⟨u', z, ε * shuffleSign (I u) (I (w ⟨k, hk⟩)), by rw [mul_mul_mul_comm, hε, au, M3],
          by rw [List.ofFn_succ', List.prod_concat]; dsimp only [val_castSucc, Fin.val_last]
             dsimp only [I] at hu z ⊢; rw [e, smul_mul_assoc, invBasis_mul_eq _ _ u'
               (by rw [hu, hw]; exact disjoint_sdiff_self_right) (by
                 rw [hu, hw, z]; exact US
                   fun _ h => ee fun m l => fp h m (Nat.le_of_succ_le l)),
               SM, CM]⟩
    obtain ⟨u, hu, ε, hε, hf⟩ := pr r le_rfl
    exact ⟨w, w1, ε, Int.eq_one_or_neg_one_of_mul_eq_one hε, hf.trans <| congrArg (_ • B ·) <|
      aC P b <| hu.trans <| ext fun _ => by
        simp [x, weylInvSet_longestWeyl, fun m : Fin r => not_le_of_gt m.2]⟩
def IsIndecompWeyl [DecidableEq (PosRoot P b)] (w : P.weylGroup) : Prop := w ≠ 1 ∧ ¬ ∃ u v :
  P.weylGroup, u ≠ 1 ∧ v ≠ 1 ∧ Disjoint (weylInvSet P b u) (weylInvSet P b v) ∧ weylInvSet P b u ∪
  weylInvSet P b v = weylInvSet P b w
theorem inversionAlgebra_minimalGenerators [LinearOrder (PosRoot P b)] :
    let indecompSet : Finset P.weylGroup := @Finset.filter P.weylGroup (IsIndecompWeyl P b) (fun _
      => Classical.propDecidable _) Finset.univ
    adjoin K ((invBasis K P b) '' (indecompSet : Set P.weylGroup)) = ⊤ ∧
    ∀ G : Finset (InversionAlgebra K P b), (↑G : Set (InversionAlgebra K P b)) ⊆ (inversionAugIdeal
      (K := K) P b : Set _) → adjoin K (↑G : Set (InversionAlgebra K P b)) = ⊤ →
      indecompSet.card ≤ G.card := by classical
  intro J; set A := adjoin K (invBasis K P b '' (J : Set P.weylGroup))
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun G _ hG => ?_⟩
  · have ne {z} (h : z ≠ 1) : (weylInvSet P b z).card ≠ 0 := mt card_eq_zero.1 (mt (hK P b).1 h)
    have hm (n) : ∀ w, (weylInvSet P b w).card = n → invBasis K P b w ∈ A := by
      induction n using Nat.strongRecOn with | ind n ih =>
        intro w hw; by_cases t : w = 1; · exact t ▸ A.one_mem
        by_cases hi : IsIndecompWeyl P b w; · exact subset_adjoin ⟨w, ee hi, rfl⟩
        obtain ⟨u, v, k, q, d, e⟩ := not_not.1 (hi ⟨t, ·⟩); have := ne k; have := ne q
        rw [← e, CU d] at hw; exact j8 (K := K) P b d e ▸
          A.smul_mem (A.mul_mem (ih _ (by omega) u rfl) (ih _ (by omega) v rfl)) _
    exact j7 (K := K) P b x ▸ A.sum_mem fun w _ => A.smul_mem (hm _ w rfl) _
  · let j : zC K P b →ₗ[K] J → K := ⟨⟨(· ∘ (↑)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have k1 : j 1 = 0 := funext fun w => b9 (b := b) (fp w.2).1
    have km {x y : zC K P b} (hx : x 1 = 0) (hy : y 1 = 0) : j (x * y) = 0 :=
      funext fun w => SZ fun u _ => SZ fun v _ =>
        if k : u = 1 then by simp [k, hx] else if q : v = 1 then by simp [q, hy]
        else if_neg fun ⟨d, e⟩ => (fp w.2).2 ⟨u, v, k, q, d, e⟩
    let S := Submodule.span K (j '' (G : Set _)); have g (z : zC K P b) : (z - z 1 • 1) 1 = 0 := by
      change z 1 - z 1 * invBasis K P b 1 1 = 0; simp [invBasis, spBasis]
    rw [← Fintype.card_coe J, ← Module.finrank_pi (R := K), ← finrank_top, ← eq_top_iff.2 fun f _ =>
      (funext fun w => dif_pos w.2 : j (fun w => if h : w ∈ J then f ⟨w, h⟩ else 0) = f) ▸
        Algebra.adjoin_induction (p := fun z _ => j z ∈ S) (fun x h => z8
          ⟨x, h, rfl⟩) (fun r => by change j (r • 1) ∈ S; simp [k1]) (fun _ _ _ _ => S.add_mem)
          (fun a c _ _ ha hc => by
            have h0 : j (a * c - a 1 • c - c 1 • a + (c 1 * a 1) • 1) = 0 := by
              simpa only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, M3, M2,
                smul_sub, SM, sub_add] using km (g a) (g c)
            simp only [MD, map_sub, MS, k1, smul_zero, A0, sub_sub, sub_eq_zero]
              at h0; exact h0 ▸ S.add_mem (S.smul_mem _ hc) (S.smul_mem _ ha))
          (hG ▸ Algebra.mem_top)]
    exact (finrank_span_le_card _).trans (by simpa using card_image_le (s := G))
def IsDynkinIndependent (J : Finset ι) : Prop := (J : Set ι) ⊆ (b.support : Set ι) ∧ ∀ i ∈ J, ∀ j ∈
  J, i ≠ j → P.pairingIn ℤ i j = 0
theorem inversionAlgebra_degOne_subalgebra_finrank [LinearOrder (PosRoot P b)] : finrank K
  (adjoin K (inversionDeg K P b 1 : Set (InversionAlgebra K P b))) = (@Finset.filter (Finset
  ι) (IsDynkinIndependent P b) (fun _ => Classical.propDecidable _) b.support.powerset).card :=
  let I := weylInvSet P b; let B := invBasis K P b
  have t {i} := b.isPos_of_mem_support (i := i); have wb := aA P b
  have jc {j} (hj : j ∈ b.support) (α : PosRoot P b) : α ∈ I (weylGroup.ofIdx P j) ↔ α = ⟨j, t hj⟩
    := by
    rw [av, ← eq_inv_of_mul_eq_one_left (cV P j)]
    exact ⟨fun n => SX (not_not.1 fun h => n (α.2.reflectionPerm hj h)), (· ▸ aa b (t hj))⟩
  (by
  classical
  have nr {i j} (hi : b.IsPos i) (hj : b.IsPos j) (e : P.root i = -P.root j) : False :=
    aa b hj <| P.root.injective (a₂ := i)
      (by rw [RP P, RS P, ← e]) ▸ hi
  have q {i j} (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j) : P.pairingIn ℤ i j = 0 ↔ ¬
    ∃ k, P.root k = P.root i + P.root j := by
    have := b.pairingIn_le_zero_of_ne hij hi hj
    have li := IsReduced.linearIndependent P hij.symm (nr (t hj) (t hi))
    have : P.chainBotCoeff j i = 0 := not_not.1 fun _ => b.sub_notMem_range_root hi hj <| by
      simpa using (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff (n := 1) li).2 (by omega)
    have := P.chainBotCoeff_sub_chainTopCoeff li
    have hm := P.root_add_nsmul_mem_range_iff_le_chainTopCoeff (n := 1) li; rw [one_smul] at hm
    exact ⟨fun _ h => by have := hm.1 h; omega, fun n => not_not.1 fun _ => n (hm.2 (by omega))⟩
  have p {α β γ} (s : IsPosRootSum P b α β γ) (g : γ.1 ∈ b.support) : False := by
    have := b.height_add s; have := Base.height_one_of_mem_support g
    have : 0 < b.height _ := α.2; have : 0 < b.height _ := β.2; omega
  have sb {S : Finset (PosRoot P b)} (hS : ∀ α ∈ S, α.1 ∈ b.support) :
      IsAddBiconvex P b S ↔ ∀ α ∈ S, ∀ β ∈ S, α ≠ β → P.pairingIn ℤ α.1 β.1 = 0 :=
    ⟨fun hb α a β c h => (q (hS α a) (hS β c) (Subtype.val_injective.ne h)).2 fun ⟨k, hk⟩ => p
      (γ := ⟨k, α.2.add β.2 hk⟩) hk (hS _ (hb.1 α β _ hk a c)),
     fun hd => ⟨fun α β γ s a c => False.elim <| if h : α = β then two_ne_zero (α := R)
        (LinearIndependent.pair_iff.1 (IsReduced.linearIndependent P (fun e => p s (by
          rw [e]; exact hS α a)) (nr γ.2 α.2)) (-1) 2 (by
            rw [neg_one_smul, two_smul, (s : P.root _ = _), h]; abel)).2
      else (q (hS α a) (hS β c) (Subtype.val_injective.ne h)).1 (hd α a β c h) ⟨_, s⟩,
      fun _ _ _ s g => (p s (hS _ g)).elim⟩⟩
  let W : Finset P.weylGroup := {w | ∀ α ∈ I w, α.1 ∈ b.support}
  set A1 := adjoin K (inversionDeg K P b 1 : Set (zC K P b))
  have h0 {z} (hz : z ∈ A1) : ∀ w ∉ W, z w = 0 := Algebra.adjoin_induction
    (fun a ha w h => ha w fun h1 => h <| by
      obtain ⟨_, a, hj⟩ := b7 P b (wb w) (card_pos.1 (h1 ▸ one_pos))
      obtain ⟨_, g⟩ := card_eq_one.1 h1
      exact ee fun _ c => by dsimp only [I] at a c; rw [g, mem_singleton] at a c; rwa [c, ← a])
    (fun r w h => mul_eq_zero_of_right r <| b9 fun e => h (e ▸ ee (by simp [I, (hK P b).2 rfl])))
    (fun _ _ _ _ a c w h => A0 (0 : K) ▸ congrArg₂ (· + ·) (a w h) (c w h))
    (fun _ _ _ _ a c _ h => SZ fun u _ => SZ fun v _ =>
      if hu : u ∈ W then if hv : v ∈ W then if_neg fun ⟨_, e⟩ =>
        h (ee fun α m => forall_mem_union.2 ⟨fp hu, fp hv⟩ α (e.symm ▸ m))
      else by simp [c v hv] else by simp [a u hu]) hz
  have wm (n) : ∀ w ∈ W, (I w).card = n → B w ∈ A1 := by induction n with
    | zero => exact fun _ _ h => (hK P b).1 (card_eq_zero.1 h) ▸ A1.one_mem
    | succ m ih =>
      intro w d hc; obtain ⟨α, hα⟩ := card_pos.1 (by omega : 0 < (I w).card)
      have hT (β) (h : β ∈ (I w).erase α) := fp d β (mem_of_mem_erase h)
      obtain ⟨v, hv⟩ := j3 P b ((sb hT).2 fun _ x _ y => (sb (fp d)).1 (wb w) _
        (mem_of_mem_erase x) _ (mem_of_mem_erase y))
      have sj : weylInvSet P b (weylGroup.ofIdx P α.1) = {α} :=
        ext fun β => (jc (fp d α hα) β).trans mem_singleton.symm
      rw [show B w = _ from j8 P b (u := weylGroup.ofIdx P α.1) (v := v)
        (by rw [sj, hv]; simp) (by rw [sj, hv, singleton_union, IE hα])]
      exact A1.smul_mem (A1.mul_mem (subset_adjoin fun _ hu => b9 fun e =>
        hu (by simp [e, sj])) (ih v (ee fun _ h => hT _ (hv ▸ h))
          (by simp [I, hv, CE hα, hc]))) _
  rw [(LinearEquiv.ofBijective (⟨⟨fun a w => a.1 w.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : A1 →ₗ[K] W
    → K)
    ⟨fun a c e => SX <| funext fun w => if h : w ∈ W then CF e ⟨w, h⟩
      else (h0 a.2 w h).trans (h0 c.2 w h).symm, fun f => ⟨⟨∑ w : W, f w • B w.1,
        A1.sum_mem fun w _ => A1.smul_mem (wm _ w.1 w.2 rfl) _⟩, funext fun u =>
          (Finset.sum_apply u.1 univ fun w : W => f w • B w.1).trans <| (sum_eq_single u
            (fun w _ h => mul_eq_zero_of_right _ (b9 (Subtype.val_injective.ne
              h.symm)))
            (by simp)).trans (by change f u * B u.1 u.1 = f u; simp [B, invBasis, spBasis])⟩⟩
    ).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  refine card_bij (fun w _ => (I w).image Subtype.val) (fun w d => by
      have hs := image_subset_iff.2 (fp d)
      refine z1.2 ⟨mem_powerset.2 hs, coe_subset.2 hs, fun _ i _ j h => ?_⟩
      obtain ⟨α, a, rfl⟩ := z3.1 i; obtain ⟨β, c, rfl⟩ := z3.1 j
      exact (sb (fp d)).1 (wb w) α a β c (ne_of_apply_ne _ h))
    (fun _ _ _ _ h => aC P b <| by
      have f {x y} (s : (I x).image Subtype.val ⊆ (I y).image Subtype.val) : I x ⊆ I y :=
        fun α m => let ⟨_, g, e⟩ := z3.1 (s (z7 _ m)); SX e ▸ g
      exact Subset.antisymm (f h.le) (f h.ge))
    fun J hJ => by
      obtain ⟨hp, _, hd⟩ := z1.1 hJ; rw [mem_powerset] at hp
      have hS (α : PosRoot P b) (h : α ∈ ({α | α.1 ∈ J} : Finset _)) := hp (z1.1 h).2
      obtain ⟨w, d⟩ := j3 P b ((sb hS).2 fun _ a _ c => hd _ (z1.1 a).2 _ (z1.1
        c).2 ∘ Subtype.val_injective.ne)
      exact ⟨w, ee fun _ m => hS _ (d ▸ m), ext fun i => by
        rw [show I w = _ from d]; exact mem_image.trans
          ⟨fun ⟨_, h, e⟩ => e ▸ (z1.1 h).2, fun h => ⟨⟨i, t (hp h)⟩, ee h, rfl⟩⟩⟩)
end SemisimpleCorollaries
section SkewAux
open Matrix
variable {K : Type u} [Field K] {m : ℕ}
lemma dK (F : Matrix (Fin m) (Fin m) K) :
    let P (A : Matrix _ _ K) := (∀ i j, j ≤ i → A i j = 0) ∧ A.transpose * F + F * A = 0
    (∀ {A B}, P A → P B → P (A + B)) ∧ P 0 ∧ (∀ (c : K) {A}, P A → P (c • A)) ∧ ∀ {A B}, P A → P B →
      P (A * B - B * A) :=
  ⟨fun a b => ⟨fun i j h => by simp [a.1 i j h, b.1 i j h],
     by rw [transpose_add, add_mul, mul_add, add_add_add_comm, a.2, b.2, add_zero]⟩,
   ⟨fun _ _ _ => rfl, by simp⟩, fun c _ a => ⟨fun i j h => by simp [a.1 i j h],
     by rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a.2, smul_zero]⟩,
   fun a b => ⟨fun i j h => by
     have f {X Y : Matrix (Fin m) (Fin m) K} (x : ∀ p q, q ≤ p → X p q = 0)
         (y : ∀ p q, q ≤ p → Y p q = 0) : (X * Y) i j = 0 := mul_apply.trans <| sum_eq_zero
       fun k _ => (le_or_gt k i).elim (by simp [x i k ·]) fun l => by simp [y k j (h.trans l.le)]
     rw [Matrix.sub_apply, f a.1 b.1, f b.1 a.1, sub_zero], by
     have f {X Y : Matrix (Fin m) (Fin m) K} (x : X.transpose * F + F * X = 0) (y : Y.transpose * F
       + F * Y = 0) : (X * Y).transpose * F = F * (Y * X) := by
       rw [transpose_mul, MA, eq_neg_of_add_eq_zero_left x, mul_neg, ← MA,
         eq_neg_of_add_eq_zero_left y, neg_mul, neg_neg, MA]
     rw [transpose_sub, sub_mul, mul_sub, f a.2 b.2, f b.2 a.2]; abel⟩⟩
private def fg (ε : Fin m → K) : @LieSubalgebra K (Matrix (Fin m) (Fin m) K) _
  yR yQ :=
  let F := of fun i j : Fin m => if i.1 + j.1 = m - 1 then ε i else 0; let h := dK F
  @LieSubalgebra.mk K _ _ yR yQ
    ⟨⟨⟨{A | (∀ i j, j ≤ i → A i j = 0) ∧ A.transpose * F + F * A = 0}, h.1⟩, h.2.1⟩, h.2.2.1⟩
    h.2.2.2
private instance (ε : Fin m → K) : LieRing (fg ε) := @LieSubalgebra.lieRing K _ _
  yR yQ _
private instance (ε : Fin m → K) : LieAlgebra K (fg ε) := @LieSubalgebra.lieAlgebra K _ _
  yR yQ _
end SkewAux
section LanglandsNonIso
open Matrix
def soOddForm (K : Type u) [Field K] (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K :=
  of fun i j => if i.1 + j.1 = 2 * n then 1 else 0
def spEvenForm (K : Type u) [Field K] (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  of fun i j => if i.1 + j.1 = 2 * n - 1 then (if i.1 < n then 1 else -1) else 0
def isSoOddUpper {K : Type u} [Field K] {n : ℕ} (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) :
  Prop := (∀ i j, j ≤ i → A i j = 0) ∧ A.transpose * soOddForm K n + soOddForm K n * A = 0
def isSpEvenUpper {K : Type u} [Field K] {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K) : Prop
  := (∀ i j, j ≤ i → A i j = 0) ∧ A.transpose * spEvenForm K n + spEvenForm K n * A = 0
def soOddNilradical (K : Type u) [Field K] (n : ℕ) : @LieSubalgebra K (Matrix (Fin (2 * n + 1)) (Fin
  (2 * n + 1)) K) _ ofAssociativeRing ofAssociativeAlgebra :=
  let h := dK (soOddForm K n)
  @LieSubalgebra.mk K _ _ ofAssociativeRing ofAssociativeAlgebra
    ⟨⟨⟨{A | isSoOddUpper A}, h.1⟩, h.2.1⟩, h.2.2.1⟩ h.2.2.2
def spEvenNilradical (K : Type u) [Field K] (n : ℕ) : @LieSubalgebra K (Matrix (Fin (2 * n)) (Fin (2
  * n)) K) _ ofAssociativeRing ofAssociativeAlgebra :=
  let h := dK (spEvenForm K n)
  @LieSubalgebra.mk K _ _ ofAssociativeRing ofAssociativeAlgebra
    ⟨⟨⟨{A | isSpEvenUpper A}, h.1⟩, h.2.1⟩, h.2.2.1⟩ h.2.2.2
instance instLieRingSoOdd (K : Type u) [Field K] (n : ℕ) : LieRing (soOddNilradical K n) :=
  @LieSubalgebra.lieRing K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instLieAlgebraSoOdd (K : Type u) [Field K] (n : ℕ) : LieAlgebra K (soOddNilradical K n) :=
  @LieSubalgebra.lieAlgebra K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instLieRingSpEven (K : Type u) [Field K] (n : ℕ) : LieRing (spEvenNilradical K n) :=
  @LieSubalgebra.lieRing K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instLieAlgebraSpEven (K : Type u) [Field K] (n : ℕ) : LieAlgebra K (spEvenNilradical K n)
  := @LieSubalgebra.lieAlgebra K _ _ ofAssociativeRing ofAssociativeAlgebra _
private lemma dl {K : Type u} [Field K] {L} [LieRing L] [LieAlgebra K L] (k) {x y : L} (a : x ∈
  derivedSeries K L k) (b : y ∈ derivedSeries K L k) : ⁅x, y⁆ ∈ derivedSeries K L (k + 1)
  := by change _ ∈ derivedSeriesOfIdeal K L _ ⊤; rw [derivedSeriesOfIdeal_succ]; exact
      LieSubmodule.lie_mem_lie a b
private lemma ja {K : Type u} [Field K] {L} [LieRing L] [LieAlgebra K L] (k) (P : Submodule K L)
  (c : ∀ x ∈ derivedSeries K L k, ∀ y ∈ derivedSeries K L k, ⁅x, y⁆ ∈ P) : (derivedSeries K L (k +
  1)).toSubmodule ≤ P := by
  change (derivedSeriesOfIdeal K L _ ⊤).toSubmodule ≤ P
  rw [derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨x, a, y, b, rfl⟩; exact c x a y b
open scoped Classical in
private lemma hN {K : Type u} [Field K] {n m : ℕ} (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0) (ε : Fin m
  → K) (τ : K) [Decidable (τ = 1)] (hm : τ = 1 ∧ m = 2 * n + 1 ∨ τ = -1 ∧ m = 2 * n) (heq : ∀ i, ε i
  = if i.1 < n then 1 else τ) : finrank K (derivedSeries K (fg ε) 2) = (n - 1) * (n - 2)
  - if τ = 1 then 1 else 0 :=
  have : m = 2 * n + 1 ∨ m = 2 * n := hm.imp And.right And.right
  have n1 : (-1 : K) ≠ 1 := fun e => h2 (by linear_combination -e)
  let rv (i : Fin m) : Fin m := ⟨m - 1 - i.1, by omega⟩
  have ri : Function.Involutive rv := fun i => FX (by dsimp [rv]; omega)
  have re {a b} : a = rv b ↔ rv a = b := ⟨(· ▸ ri b), (· ▸ (ri a).symm)⟩
  have hε (i) : ε (rv i) = τ * ε i := by
    simp only [heq, rv]; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [M3, ite_self, ite_self]
    · by_cases h : i.1 < n <;> [rw [if_neg (by omega), if_pos h, M2];
        rw [if_pos (by omega), if_neg h, neg_mul_neg, M2]]
  have sq (i) : ε i * ε i = 1 := by
    rw [heq]; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> split_ifs <;> norm_num
  have ad (a b : Fin m) : a.1 + b.1 = m - 1 ↔ a = rv b := by simp only [Fin.ext_iff, rv]; omega
  let F : Matrix (Fin m) (Fin m) K := of fun i j => if i.1 + j.1 = m - 1 then ε i else 0
  have jc {A : Matrix (Fin m) (Fin m) K} : A.transpose * F + F * A = 0 ↔ ∀ i j, A (rv j) (rv i) =
    -(ε i * ε j) * A i j := by
    have c (i j) : (A.transpose * F + F * A) (rv i) j =
        τ * (ε j * A (rv j) (rv i) + ε i * A i j) := by
      simp only [F, Matrix.add_apply, mul_apply, transpose_apply, of_apply, ad, mul_ite, ite_mul,
        M0, M1, sum_ite_eq, sum_ite_eq', MU, ↓reduceIte, ri.injective.eq_iff, hε i, hε j]; ring
    exact ⟨fun h i j => by
        have h0 : _ = (0 : K) := (c i j).symm.trans (CF (CF h (rv i)) j)
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [linear_combination ε j * h0 - A (rv j) (rv i) *
          sq j; linear_combination -ε j * h0 - A (rv j) (rv i) * sq j],
      fun h => Matrix.ext fun i j => by
        rw [← ri i, c, h, Matrix.zero_apply]; linear_combination -τ * ε (rv i) * A (rv i) j * sq j⟩
  have sk (z : fg ε) := jc.1 z.2.2
  let U (r s : Fin m) : Matrix _ _ K := single r s 1 - (ε r * ε s) • single (rv s) (rv r) 1
  have ua (r s i j) : U r s i j = (if r = i ∧ s = j then 1 else 0) -
      ε r * ε s * if rv s = i ∧ rv r = j then 1 else 0 := rfl
  have ⟨E, hEv⟩ : ∃ E : ∀ r s : Fin m, r.1 < s.1 → fg ε, ∀ r s h, (E r s h).1 = U r s :=
    ⟨fun r s h => ⟨U r s, fun i j jf => by
      have : j.1 ≤ i.1 := jf; simp only [ua, Fin.ext_iff, rv]
      rw [if_neg (by omega), if_neg (by omega), M0, sub_zero],
    jc.2 fun i j => by
      have p (x y) : -(ε i * ε j) * (if x = i ∧ y = j then 1 else 0) =
          -(if x = i ∧ y = j then ε x * ε y else 0) := by
        split_ifs with c <;> [rw [c.1, c.2, M2]; rw [M0, neg_zero]]
      simp_rw [ua, mul_sub, mul_left_comm (-(ε i * ε j)), p]
      simp only [mul_neg, mul_ite, M2, M0, ri.injective.eq_iff, re, and_comm (a := s =
        j), and_comm (a := rv r = j), hε s, hε r, show
          ε r * ε s * (τ * ε s * (τ * ε r)) = 1 by
          rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linear_combination ε r * ε r * sq s + sq r]
      abel⟩, fun _ _ _ => rfl⟩
  have ul {a b c d : Fin m} (da : d ≠ a) (ac : a ≠ rv c) : U a b * U c d - U c d * U a b = (if b =
    c then U a d else 0) - if b = rv d then (ε c * ε d) • U a (rv c) else 0 := by
    have sm (p q r s : Fin m) : single p q (1 : K) * single r s 1 = if q = r then single p s 1 else
      0 := by
      split_ifs with h <;> simp [h, single_mul_single_same, single_mul_single_of_ne]
    have e1 : ε a * ε c * (ε c * ε d) = ε a * ε d := by linear_combination ε a * ε d * sq c
    have e2 : ε c * ε d * (ε a * ε (rv c)) = ε a * ε (rv d) := by
      rw [hε c, hε d]; linear_combination τ * ε a * ε d * sq c
    simp only [U, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, SM, sm, ri _,
      ri.injective.eq_iff, da, da.symm, ac.symm, mt re.2 ac, ↓reduceIte, smul_zero, sub_zero,
      zero_sub, eq_comm (a := c), show d = rv b ↔ b = rv d from re.trans eq_comm]
    by_cases p : b = c <;> by_cases q : b = rv d <;> [subst b; subst b; subst q; skip] <;>
      [simp only [← q, ↓reduceIte, e1, e2]; simp only [q, ↓reduceIte, e1, smul_zero];
       simp only [p, ↓reduceIte, e2, smul_zero]; simp only [p, q, ↓reduceIte, smul_zero]] <;> abel
  let p0 : Fin m × Fin m := (⟨n - 3, by omega⟩, ⟨n + 1, by omega⟩)
  let D := derivedSeries K (fg ε)
  have st (t) (sub : ∀ {a b : Fin m} (h : a.1 < b.1), a.1 + b.1 ≤ 2 * n - 1 → a.1 + 2 * t ≤ b.1 →
    E a b h ∈ D t) (ht : t ≤ 1) {r s : Fin m} (hs : r.1 + s.1 ≤ 2 * n - 1) (hd : r.1 + 2 * (t + 1) ≤
    s.1) (hp : t = 1 → τ = 1 → (r, s) ≠ p0) : E r s (by omega) ∈ D (t + 1) := by
    have mk (a b c d : Fin m) (z : K) (p : a.1 < b.1) (q : c.1 < d.1) (x : E a b p ∈ D t)
        (y : E c d q ∈ D t) (e : z • (U a b * U c d - U c d * U a b) = U r s) :
        E r s (by omega) ∈ D (t + 1) := by
      have h := (D (t + 1)).toSubmodule.smul_mem z (dl t x y)
      rwa [show z • ⁅E a b p, E c d q⁆ = E r s (by omega) from SX (by
        change z • ((E a b p).1 * (E c d q).1 - (E c d q).1 * (E a b p).1) = (E r s _).1
        rwa [hEv, hEv, hEv])] at h
    by_cases hl : r.1 + (t + 1) + s.1 ≤ 2 * n - 1
    · let k : Fin m := ⟨r.1 + (t + 1), by omega⟩; have : k.1 = r.1 + (t + 1) := rfl
      refine mk r k k s (if k = rv s then 2⁻¹ else 1) (by omega) (by omega)
        (sub (by omega) (by omega) (by omega)) (sub (by omega) hl (by omega)) ?_
      rw [ul (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by dsimp [rv]; omega)), if_pos rfl]
      split_ifs with e <;> [have := (ad k s).2 e; simp]
      rw [re.1 e, e, hε, MA, sq, M2, (hm.resolve_left (by omega)).1]
      simp [← two_smul K, inv_smul_smul₀ h2]
    · have jd : τ = 1 → 2 * n - s.1 + 2 * t ≤ n := fun e => not_not.1 fun _ =>
        hp (by rcases hm with _ | ⟨rfl, _⟩ <;> [omega; exact (n1 e).elim]) e
          (by ext <;> dsimp [p0] <;> omega)
      let k : Fin m := ⟨if τ = 1 then n else r.1 + (t + 1), by split_ifs <;> omega⟩
      let u := rv s; let v := rv k
      have ⟨k1, uv, nv, k2, k3, k4, k5, k6⟩ : r.1 < k.1 ∧ u.1 < v.1 ∧ n ≤ v.1 ∧ k.1 + s.1 ≠ m - 1 ∧
          r.1 + k.1 ≤ 2 * n - 1 ∧ r.1 + 2 * t ≤ k.1 ∧ u.1 + v.1 ≤ 2 * n - 1 ∧ u.1 + 2 * t ≤ v.1 :=
        by dsimp only [u, v, k, rv]; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> split_ifs with e <;>
             [have := jd rfl; exact (e rfl).elim; exact (n1 e).elim; skip] <;> omega
      refine mk r k u v (-τ) k1 uv (sub k1 k3 k4) (sub uv k5 k6) ?_
      rw [ul (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by rw [ri]; omega)),
        if_neg (mt (ad k s).2 k2), if_pos (ri k).symm, heq u, if_pos (by dsimp [u, rv]; omega),
        heq v, if_neg (not_lt.2 nv), ri]
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp only [one_mul, one_smul, neg_smul, smul_neg, zero_sub, neg_neg]
  have de (k) {i j} (h : ∀ x ∈ D k, ∀ y ∈ D k, ∀ r, x.1 i r = 0 ∨ y.1 r j = 0) {z}
      (hz : z ∈ D (k + 1)) : z.1 i j = 0 := ja k (LinearMap.ker
    (⟨⟨fun w => w.1 i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : fg ε →ₗ[K] K)) (fun x a y b => by
      have f {u v} (p : u ∈ D k) (q : v ∈ D k) : (u.1 * v.1) i j = 0 := mul_apply.trans <|
        SZ fun r _ => (h u p v q r).elim (by simp [·]) (by simp [·])
      exact sub_eq_zero.2 ((f a b).trans (f b a).symm)) hz
  have b1 {i j : Fin m} (h : j.1 < i.1 + 2) {z} := de 0 (i := i) (j := j) (z := z) fun x _ y _ r =>
    (le_or_gt r i).imp (x.2.1 i r) fun _ => y.2.1 r j (Fin.le_def.2 (by omega))
  have an {z : fg ε} (ht : τ = 1) {a b : Fin m} (h : a.1 + b.1 = 2 * n) : z.1 a b = 0 := by
    have := (hm.resolve_right (n1 <| ·.1.symm.trans ht)).2; have s := sk z a b
    simp only [heq, ht, ite_self, M2, ← (ad a b).1 (by omega), ← (ad b a).1 (by omega)] at s
    exact mul_left_cancel₀ h2 (by linear_combination s : 2 * z.1 a b = 2 * 0)
  let J : Finset (Fin m × Fin m) := {p | p.1.1 + 4 ≤ p.2.1 ∧ p.1.1 + p.2.1 ≤ 2 * n - 1}
  let I := if τ = 1 then J.erase p0 else J
  let pr : D 2 →ₗ[K] I → K := ⟨⟨fun v p => v.1.1 p.1.1 p.1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have bj : Bijective pr := ⟨fun u v h => SX <| eq_of_sub_eq_zero <| SX <| Matrix.ext fun i j => by
      let x := u.1 - v.1; have hx : x ∈ D 2 := sub_mem u.2 v.2
      have lo (a b : Fin m) (hl : a.1 + b.1 ≤ m - 1) : x.1 a b = 0 :=
        if h4 : b.1 < a.1 + 4 then de 1 (fun _ p _ q r => (lt_or_ge r.1 (a.1 + 2)).imp
          (b1 · p) fun _ => b1 (by omega) q) hx
        else if hi : (a, b) ∈ I then sub_eq_zero.2 (CF h ⟨(a, b), hi⟩) else by
          have ⟨ht, _⟩ := hm.resolve_right fun ⟨e, _⟩ =>
            hi (by simp only [I, if_neg (e ▸ n1)]; exact ee (by dsimp only; omega))
          exact if hd : a.1 + b.1 = 2 * n then an ht hd else if ne : (a, b) = p0 then by
            have : a.1 = n - 3 ∧ b.1 = n + 1 := by simpa [Prod.ext_iff, Fin.ext_iff, p0] using ne
            exact de 1 (fun _ p _ q k => if hk : k.1 < n - 1 then .inl (b1 (by omega) p)
              else .inr (if _ : k.1 = n - 1 then an ht (by omega) else b1 (by omega) q)) hx
          else (hi (by simp only [I, if_pos ht]; exact z4.2 ⟨ne, ee (by dsimp only; omega)⟩)
            ).elim
      change x.1 i j = 0; exact if hl : i.1 + j.1 ≤ m - 1 then lo i j hl else by
        simpa only [ri _, lo (rv j) (rv i) (by dsimp [rv]; omega), mul_zero] using
          sk x (rv j) (rv i),
    fun g => have hp (p : I) : p.1.1.1 + 4 ≤ p.1.2.1 ∧ p.1.1.1 + p.1.2.1 ≤ 2 * n - 1 :=
        (z1.1 ((show I ⊆ J by dsimp [I]; split_ifs <;> simp [erase_subset]) p.2)).2
      let bE (p : I) : D 2 := ⟨E p.1.1 p.1.2 (by have := (hp p).1; omega),
        st 1 (fun _ a b => st 0 (fun _ _ _ => trivial) zero_le_one a b nofun) le_rfl (hp p).2
          (hp p).1 fun _ ht => (z4.1 (by simpa only [I, if_pos ht] using p.2)).1⟩
      ⟨∑ p : I, (g p * if p.1.1.1 + p.1.2.1 = m - 1 then 2⁻¹ else 1) • bE p, funext fun ⟨⟨i, j⟩, hq⟩
        => by
        have : i.1 + 4 ≤ j.1 ∧ i.1 + j.1 ≤ 2 * n - 1 := hp ⟨(i, j), hq⟩
        have hpr (q : I) : pr (bE q) ⟨(i, j), hq⟩ = U q.1.1 q.1.2 i j :=
          CF (CF (hEv q.1.1 q.1.2 _) i) j
        simp only [map_sum, MS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpr]
        rw [sum_eq_single ⟨(i, j), hq⟩ (fun ⟨⟨r, s⟩, hr⟩ _ ne =>
          mul_eq_zero_of_right _ (by
            have : r.1 + s.1 ≤ 2 * n - 1 := (hp ⟨(r, s), hr⟩).2
            have je : ¬(r = i ∧ s = j) := fun ⟨a, b⟩ => ne (by subst a b; rfl)
            simp only [ua, je, show ¬(rv s = i ∧ rv r = j) by simp only [Fin.ext_iff, rv]; omega,
              ↓reduceIte, M0, sub_zero])) fun x => (x (MU _)).elim]
        simp only [ua, and_self, ↓reduceIte, show rv j = i ∧ rv i = j ↔ i.1 + j.1 = m - 1 by
          simp only [Fin.ext_iff, rv]; omega]
        split_ifs with d <;> [rw [congrArg ε ((ad i j).1 d), hε, mul_assoc τ, sq, mul_one,
          (hm.resolve_left (by omega)).1]; simp]
        simp [← two_mul, mul_assoc, inv_mul_cancel₀ h2]⟩⟩
  have hJ : J.card = (n - 1) * (n - 2) := by
    have h1 (i : Fin m) : ({j : Fin m | i.1 + 4 ≤ j.1 ∧ i.1 + j.1 ≤ 2 * n - 1} : Finset _).card =
        2 * (n - 2 - i.1) := (congrArg card (ext fun _ => by
          simp only [mem_filter, MU, true_and]; omega)).trans
      ((j5 (x := i.1 + 4) (y := 2 * n - i.1) (by omega)).trans (by omega))
    have sr (k) : (∑ r ∈ range k, 2 * (k - r)) = (k + 1) * k := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [sum_range_succ', Nat.add_sub_add_right, tsub_zero, ih]; ring
    rw [show J.card = ∑ i : Fin m, 2 * (n - 2 - i.1) by simp_rw [← h1, card_filter]; simp only [J,
        card_filter, ← sum_product', univ_product_univ], Fin.sum_univ_eq_sum_range fun r =>
        2 * (n - 2 - r), ← sum_subset (range_mono (by omega : n - 2 ≤ m)) fun _ _ h => by
        rw [mem_range] at h; omega, sr, show n - 2 + 1 = n - 1 by omega]
  (by
  rw [(LinearEquiv.ofBijective pr bj).finrank_eq, Module.finrank_pi, Fintype.card_coe, ← hJ]
  dsimp only [I]; split_ifs <;> [exact CE (ee (by dsimp [p0]; omega)); rfl])
open scoped Classical in
theorem soOdd_spEven_nilradical_noniso (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (h2 : (2 : K) ≠
  0) : finrank K (LieAlgebra.derivedSeries K (soOddNilradical K n) 2) = n ^ 2 - 3 * n + 1 ∧
  finrank K (LieAlgebra.derivedSeries K (spEvenNilradical K n) 2) = (n - 1) * (n - 2) ∧ ¬
  Nonempty (soOddNilradical K n ≃ₗ⁅K⁆ spEvenNilradical K n) :=
  have g : (n - 1) * (n - 2) = n ^ 2 - 3 * n + 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have : (3 + k) ^ 2 = k * k + 6 * k + 9 ∧ (k + 2) * (k + 1) = k * k + 3 * k + 2 :=
      ⟨by ring, by ring⟩
    rw [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega]; omega
  let D := derivedSeries K; let L1 := soOddNilradical K n; let L2 := spEvenNilradical K n
  have hF {k r} {G H : @LieSubalgebra K (Matrix (Fin k) (Fin k) K) _ ofAssociativeRing
      ofAssociativeAlgebra} (h : ∀ A, A ∈ G ↔ A ∈ H) : finrank K (D G 2) = r →
      finrank K (D H 2) = r := (@LieSubalgebra.ext K _ _ ofAssociativeRing ofAssociativeAlgebra
        G H h) ▸ id
  have c : finrank K (D L1 2) = n ^ 2 - 3 * n + 1 := hF (fun _ => Iff.rfl)
    ((hN hn h2 _ 1 (.inl ⟨rfl, rfl⟩) fun _ => (ite_self _).symm).trans (by rw [if_pos rfl, g]; rfl))
  have d : finrank K (D L2 2) = (n - 1) * (n - 2) := hF (fun _ => Iff.rfl) ((hN hn h2 _ (-1)
    (.inr ⟨rfl, rfl⟩) fun _ => rfl).trans
      (by rw [if_neg fun e => h2 (by linear_combination -e)]; rfl))
  (by
  refine ⟨c, d, fun ⟨e⟩ => ?_⟩
  have p (j) {z} (hz : z ∈ D L2 j) : e.symm z ∈ D L1 j := by induction j generalizing z with
    | zero => trivial
    | succ j ih => exact ja j ((D L1 (j + 1)).toSubmodule.comap e.symm.toLinearMap) (fun _ a _ b
        => show e.symm ⁅_, _⁆ ∈ _ from e.symm.map_lie _ _ ▸ dl j (ih a) (ih b)) hz
  let f : D L2 2 →ₗ[K] D L1 2 := ⟨⟨fun x => ⟨e.symm x, p 2 x.2⟩, fun _ _ => SX (MD e.symm _ _)⟩,
    fun _ _ => SX (MS e.symm _ _)⟩
  have le := LinearMap.finrank_le_finrank_of_injective (f := f)
    fun _ _ h => SX (e.symm.injective (Subtype.ext_iff.1 h))
  exact (by omega : ¬(n - 1) * (n - 2) ≤ n ^ 2 - 3 * n + 1) (d.symm.trans_le (le.trans_eq c)))
end LanglandsNonIso
def PosPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
private abbrev yV := @PosPair
instance instFintypePosPair (n : ℕ) : Fintype (PosPair n) := Subtype.fintype _
instance instLinearOrderPosPair (n : ℕ) : LinearOrder (PosPair n) := LinearOrder.lift' (fun p :
  PosPair n => toLex p.1) fun _ _ h => Subtype.ext (ofLex.injective h)
def mkPosPair {n : ℕ} (i j : Fin n) (h : i < j) : PosPair n := ⟨(i, j), h⟩
private lemma aY {n : ℕ} (i j : Fin n) (h : i < j) : (mkPosPair i j h).1 = (i, j) := rfl
def strictUpperTriangular (K : Type u) [Field K] (n : ℕ) : @LieSubalgebra K (Matrix (Fin n) (Fin n)
  K) _ ofAssociativeRing ofAssociativeAlgebra :=
  let h := dK (0 : Matrix (Fin n) (Fin n) K)
  let z (A : Matrix (Fin n) (Fin n) K) : A.transpose * 0 + 0 * A = 0 :=
    (congrArg₂ (· + ·) (mul_zero _) (zero_mul _)).trans (add_zero 0)
  @LieSubalgebra.mk K _ _ ofAssociativeRing ofAssociativeAlgebra
    ⟨⟨⟨{A | ∀ i j : Fin n, j ≤ i → A i j = 0}, fun {_ _} a b => (h.1 ⟨a, z _⟩ ⟨b, z _⟩).1⟩,
      h.2.1.1⟩, fun c {_} a => (h.2.2.1 c ⟨a, z _⟩).1⟩ fun {_ _} a b =>
      (h.2.2.2 ⟨a, z _⟩ ⟨b, z _⟩).1
instance instLieRingSUT (K : Type u) [Field K] (n : ℕ) : LieRing (strictUpperTriangular K n) :=
  @LieSubalgebra.lieRing K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instLieAlgebraSUT (K : Type u) [Field K] (n : ℕ) : LieAlgebra K (strictUpperTriangular K n)
  := @LieSubalgebra.lieAlgebra K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instFinDimSUT (K : Type u) [Field K] (n : ℕ) : FiniteDimensional K (strictUpperTriangular K
  n) :=
  let _ : LieRing (Matrix (Fin n) (Fin n) K) := ofAssociativeRing
  let _ : LieAlgebra K (Matrix (Fin n) (Fin n) K) := ofAssociativeAlgebra; inferInstance
def permInvSet {n : ℕ} (π : Perm (Fin n)) : Finset (PosPair n) := univ.filter fun p => π p.1.2
  < π p.1.1
private abbrev yU := @permInvSet
private lemma a9 {n : ℕ} {π : Perm (Fin n)} {p : yV n} :
  p ∈ permInvSet π ↔ π p.1.2 < π p.1.1 := by simp [permInvSet]
def IsPairBiconvex {n : ℕ} (S : Finset (PosPair n)) : Prop := (∀ i j k : Fin n, (hij : i < j) → (hjk
  : j < k) → mkPosPair i j hij ∈ S → mkPosPair j k hjk ∈ S → mkPosPair i k (lt_trans hij hjk) ∈ S) ∧
  (∀ i j k : Fin n, (hij : i < j) → (hjk : j < k) → mkPosPair i k (lt_trans hij hjk) ∈ S → mkPosPair
  i j hij ∈ S ∨ mkPosPair j k hjk ∈ S)
private abbrev zK := @IsPairBiconvex
def tripleDefect {n : ℕ} (S : Finset (PosPair n)) : ℕ :=
  (univ.filter fun t : Fin n × Fin n × Fin n => if h : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
    (mkPosPair t.1 t.2.1 h.1 ∈ S ∧ mkPosPair t.2.1 t.2.2 h.2 ∈ S ∧ mkPosPair t.1 t.2.2 (lt_trans h.1
      h.2) ∉ S) ∨ (mkPosPair t.1 t.2.2 (lt_trans h.1 h.2) ∈ S ∧ mkPosPair t.1 t.2.1 h.1 ∉ S ∧
      mkPosPair t.2.1 t.2.2 h.2 ∉ S) else False).card
private lemma jb {n : ℕ} (S : Finset (yV n)) : tripleDefect S = 0 ↔
  zK S := by
  simp only [tripleDefect, card_eq_zero, eq_empty_iff_forall_notMem, mem_filter, MU, true_and]
  refine ⟨fun h => ⟨fun i j k a b x y => not_not.1 fun z => h (i, j, k) (by
      rw [dif_pos ⟨a, b⟩]; exact .inl ⟨x, y, z⟩), fun i j k a b z => not_not.1 fun p => h (i, j, k)
      (by rw [dif_pos ⟨a, b⟩]; exact .inr ⟨z, mt .inl p, mt .inr p⟩)⟩, fun ⟨c, d⟩ _ => ?_⟩
  split_ifs with h <;> [exact (·.elim (fun ⟨x, y, z⟩ => z (c _ _ _ h.1 h.2 x y))
    fun ⟨z, x, y⟩ => (d _ _ _ h.1 h.2 z).elim x y); exact id]
private def ej {n : ℕ} (S : Finset (yV n)) (i j : Fin n) : Prop :=
  if h : i < j then mkPosPair i j h ∉ S else if h' : j < i then mkPosPair j i h' ∈ S else False
private lemma ti {n : ℕ} {S : Finset (PosPair n)} (i) : ¬ ej S i i := by simp [ej]
private lemma ta {n : ℕ} {S : Finset (yV n)} {i j} (h : i ≠ j) : ej S j i ↔ ¬ ej S i j
  := by rcases LG h with l | l <;> simp [ej, l, not_lt.2 l.le]
open scoped Classical in
theorem tripleDefect_le {n : ℕ} (S : Finset (PosPair n)) :
    tripleDefect S ≤ n * (n ^ 2 - 1) / 24 :=
  let s (g : Fin n → Fin n → Fin n → ℤ) := ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0
  let W (f : Fin n → Fin n → ℤ) (i j k) := f i j * f i k + f j i * f j k + f k i * f k j
  have pr (f : Fin n → Fin n → ℤ) (h0 : ∀ i, f i i = 0) (h2 : ∀ i j, f i j * f i j = f i j) : 2 * s
    (W f) = ∑ a, (∑ b, f a b) * ((∑ b, f a b) - 1) := by
    have w : s (W f) = ∑ a, ∑ b, ∑ c, if b < c then f a b * f a c else 0 := by
      simp only [s, W, show ∀ (p) [Decidable p] (x y z : ℤ), (if p then x + y + z else 0) =
        (if p then x else 0) + (if p then y else 0) + if p then z else 0 by intros; split_ifs <;>
        simp, SA]
      rw [sum_comm (f := fun i j => ∑ k, if i < j ∧ j < k then f j i * f j k else 0)]
      simp_rw [sum_comm (f := fun j k => if _ < j ∧ j < k then f k _ * f k j else 0)]
      rw [sum_comm (f := fun i k => ∑ j, if i < j ∧ j < k then f k i * f k j else 0)]
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      by_cases h : b < c
      · rcases lt_trichotomy a b with x | rfl | x
        · simp [h, x, not_lt.2 x.le, not_lt.2 (x.trans h).le]
        · simp [h, not_lt.2 h.le, h0]
        · rcases lt_trichotomy a c with y | rfl | y <;> [skip; simp [h, not_lt.2 h.le, h0]; skip]
            <;> simp [h, x, y, not_lt.2 x.le, not_lt.2 y.le]
      · simp only [h, and_false, false_and, ↓reduceIte, zero_add, A0, ite_eq_right_iff]
        exact fun p => (h (p.1.trans p.2)).elim
    rw [w, FM]; refine sum_congr rfl fun a _ => ?_
    have p (b c) : f a b * f a c = (if b = c then f a b else 0) + (if b < c then f a b * f a c else
      0) + if c < b then f a b * f a c else 0 := by
      rcases lt_trichotomy b c with l | rfl | l <;> [skip; simp [h2]; skip] <;>
        simp [l, l.ne, l.ne', not_lt.2 l.le]
    have : (∑ b, f a b) * ∑ c, f a c = (∑ b, f a b) + 2 * ∑ b, ∑ c, if b < c then f a b * f a c else
      0 := by
      conv_lhs => rw [FS]; arg 2; ext b; rw [FM]; arg 2; ext c; rw [p]
      simp only [SA, sum_ite_eq, MU, ↓reduceIte, add_assoc, two_mul]
      exact congrArg (fun z : ℤ => _ + (_ + z)) (sum_comm.trans <| sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by simp [mul_comm])
    linarith
  let e (i j : Fin n) : ℤ := if ej S i j then 1 else 0; let d (i) := ∑ j, e i j
  have c1 (i : Fin n) : (∑ j, if i = j then (0 : ℤ) else 1) = n - 1 := by
    simp [show ∀ j, (if i = j then (0 : ℤ) else 1) = 1 - if i = j then 1 else 0 by
      intros; split_ifs <;> rfl]
  have hd : 2 * ∑ i, d i = n * ((n : ℤ) - 1) := by
    rw [two_mul, show (∑ i, d i) + ∑ i, d i = ∑ i, ∑ j, if i = j then 0 else 1 by
      dsimp only [d]; nth_rw 2 [sum_comm]; simp_rw [← SA]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => if h : i = j then
        by simp [h, e, ti] else by
          by_cases p : ej S i j <;> simp [e, h, p, (ta h).2, (ta (Ne.symm h)).1]]
    simp [c1]; ring
  have he := pr e (by simp [e, ti]) fun i j => by by_cases p : ej S i j <;> simp [e, p]
  have w := pr (fun i j => if i = j then 0 else 1) (by simp) fun _ _ => by split_ifs <;> rfl
  (by
  rw [show s (W _) = s fun _ _ _ => 3 from sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by split_ifs with h <;> [simp [W, h.1.ne, h.1.ne', h.2.ne, h.2.ne',
      (h.1.trans h.2).ne, (h.1.trans h.2).ne']; rfl]] at w
  simp only [c1, sum_const, card_univ, FF, nsmul_eq_mul] at w
  have jc : 3 * (tripleDefect S : ℤ) + 3 * s (W e) = s fun _ _ _ => 3 := by
    simp only [s, W, tripleDefect, card_filter, Nat.cast_sum, ← sum_product', univ_product_univ,
      FM, ← SA]; refine sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
    by_cases h : i < j ∧ j < k; swap; · simp [h]
    simp only [h, and_self, e, ej, h.1.trans h.2, not_lt.2 h.1.le, not_lt.2 h.2.le, not_lt.2
      (h.1.trans h.2).le, ↓reduceDIte, ↓reduceIte]
    by_cases p : mkPosPair i j h.1 ∈ S <;> by_cases q : mkPosPair j k h.2 ∈ S <;>
      by_cases r : mkPosPair i k (h.1.trans h.2) ∈ S <;> (split_ifs <;> first | omega | tauto)
  have t := sum_nonneg fun i (_ : i ∈ univ) => (sq_nonneg ((n : ℤ) - 1 - 2 * d i)).trans_eq
    (by ring : _ = ((n : ℤ) - 1) ^ 2 - 4 * (n - 2) * d i + 4 * (d i * (d i - 1)))
  simp only [SA, sum_sub_distrib, ← FM, sum_const, card_univ, FF, nsmul_eq_mul] at t
  refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_; rcases n with _ | m; · simp [tripleDefect]
  zify [Nat.one_le_pow 2 (m + 1) m.succ_pos]; push_cast at hd he w jc t ⊢; nlinarith)
private lemma a6 {n : ℕ} (π : Perm (Fin n)) : zK
  (permInvSet π) := ⟨fun _ _ _ _ _ a b => a9.2 ((a9.1 b).trans
  (a9.1 a)), fun i j _ _ _ c => (lt_or_ge (π j) (π i)).imp a9.2
  (a9.2 ∘ (a9.1 c).trans_le)⟩
open scoped Classical in
theorem isPairBiconvex_iff_existsUnique_permInvSet {n : ℕ} (S : Finset (PosPair n)) : IsPairBiconvex
  S ↔ ∃! π : Perm (Fin n), permInvSet π = S :=
  let d (i) := univ.filter (ej S · i)
  have ck (π : Perm (Fin n)) (hπ : permInvSet π = S) (i) : (π i).1 = (d i).card := by
    have p (j) : ej S j i ↔ π j < π i := by
      subst hπ; rcases lt_trichotomy j i with l | rfl | l
      · simp [ej, l, a9, aY, le_iff_lt_or_eq, π.injective.eq_iff, l.ne]
      · simp [ej]
      · simp [ej, l, not_lt.2 l.le, a9, aY]
    rw [show d i = (Iio (π i)).map π.symm.toEmbedding by ext; simp [d, p], card_map, Fin.card_Iio]
  (by
  refine ⟨fun ⟨ht, hc⟩ => ?_, fun ⟨π, h, _⟩ => h ▸ a6 π⟩
  have t {a b c} (h1 : a < b) (h2 : b < c) : ¬ (ej S a b ∧ ej S b c ∧ ej S c a ∨ ej S a c ∧
    ej S c b ∧ ej S b a) := by
    simp only [ej, h1, h2, h1.trans h2, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt (h1.trans
      h2), ↓reduceDIte]
    exact (·.elim (fun ⟨x, y, z⟩ => (hc _ _ _ h1 h2 z).elim x y)
      fun ⟨z, y, x⟩ => z (ht _ _ _ h1 h2 x y))
  have ne {x y} (h : ej S x y) : x ≠ y := fun e => ti x (e.symm ▸ h)
  have tr {a b c} (ab : ej S a b) (bc : ej S b c) : ej S a c := not_not.1 fun na => by
    have w := (ta (fun e => (ta (ne ab)).1 (e ▸ bc) ab)).2 na
    have cy {x y z} (p : ej S x y) (q : ej S y z) (r : ej S z x) (h : x < y) : False :=
      (LG (ne q)).elim (t h · (.inl ⟨p, q, r⟩)) fun g =>
        (LG (ne r).symm).elim (t · g (.inr ⟨p, q, r⟩)) (t · h (.inl ⟨r, p, q⟩))
    exact (LG (ne ab)).elim (cy ab bc w) fun h => (LG (ne bc)).elim (cy bc
      w ab) fun g => cy w ab bc (g.trans h)
  let f (i : Fin n) : Fin n := ⟨(d i).card, by simpa using card_lt_card (ssubset_univ_iff.2
    fun e : d i = univ => ti i (z1.1 (show i ∈ d i from e.symm ▸ MU i)).2)⟩
  have k {a b} (h : ej S a b) : f a < f b := mk_lt_mk.2 <| card_lt_card ⟨fun _ x =>
    ee (tr (z1.1 x).2 h), fun s => ti a (z1.1 (s (ee h))).2⟩
  let π := ofBijective f <| Finite.injective_iff_bijective.1 fun a b e => not_not.1
    fun h => (em (ej S a b)).elim (fun l => (k l).ne e) fun l => (k ((ta h).2 l)).ne' e
  have hπ : permInvSet π = S := ext fun p => a9.trans
    ⟨fun l => not_not.1 fun m => lt_asymm l (k (by simp only [ej, p.2, ↓reduceDIte]; exact m)),
     fun m => k (by simp only [ej, p.2, not_lt_of_gt p.2, ↓reduceDIte]; exact m)⟩
  exact ⟨π, hπ, fun σ h => EX fun i => FX ((ck σ h i).trans (ck π hπ i).symm)⟩)
private abbrev zP := @isPairBiconvex_iff_existsUnique_permInvSet
def PermInversionAlgebra (K : Type u) [Field K] (n : ℕ) : Type u := Perm (Fin n) → K
private abbrev zI := @PermInversionAlgebra
instance instAddCommGroupPermInvAlg (K : Type u) [Field K] (n : ℕ) : AddCommGroup
  (PermInversionAlgebra K n) := Pi.addCommGroup
instance instModulePermInvAlg (K : Type u) [Field K] (n : ℕ) : Module K (PermInversionAlgebra K n)
  := Pi.module _ _ K
def permBasis (K : Type u) [Field K] {n : ℕ} (π : Perm (Fin n)) : PermInversionAlgebra K n :=
  spBasis K π
private abbrev zB := @permBasis
private lemma ak (n : ℕ) : Injective (@permInvSet n) := fun a b h =>
  let ⟨_, _, u⟩ := (zP _).1 (a6 b)
  (u a h).trans (u b rfl).symm
private lemma aq (n : ℕ) : permInvSet (1 : Perm (Fin n)) = ∅ := by
  ext p; simp [a9, not_lt_of_gt p.2]
lemma fT {K : Type u} [Field K] {n : ℕ} (a b c : PermInversionAlgebra K n) : spMul K
  (@permInvSet n) (spMul K (@permInvSet n) a b) c = spMul K (@permInvSet n) a (spMul K (@permInvSet
  n) b c) := d4 (ak n) (fun u v z d1 d2 d3 w hw => by
    have pb := @a6 n; let P := @permInvSet n
    have cl {X Y Z} (x : IsPairBiconvex X) (y : IsPairBiconvex Y) (z : IsPairBiconvex Z)
        (d : Disjoint Z (X ∪ Y)) (e : X ∪ Y ∪ Z = permInvSet w) : ∃ q, X ∪ Y = permInvSet q :=
      let ⟨q, h, _⟩ := (zP _).1 ⟨fun _ _ _ a b p r =>
        (mem_union.1 (e.symm ▸ (pb w).1 _ _ _ a b (e ▸ mem_union_left Z p) (e ▸ mem_union_left Z
          r))).resolve_right fun g => (z.2 _ _ _ a b g).elim
            (disjoint_left.1 d · p) (disjoint_left.1 d · r), fun _ _ _ a b g => (mem_union.1 g).elim
          (fun h => (x.2 _ _ _ a b h).imp (mem_union_left Y) (mem_union_left Y))
          fun h => (y.2 _ _ _ a b h).imp (mem_union_right X) (mem_union_right X)⟩; ⟨q, h.symm⟩
    exact ⟨fun _ => cl (pb v) (pb z) (pb u) (disjoint_union_right.2 ⟨d1, d3⟩)
        (by rw [union_comm _ (P u), ← union_assoc, hw]),
      fun _ => cl (pb u) (pb v) (pb z) (disjoint_union_right.2 ⟨d3.symm, d2.symm⟩) hw⟩) a b c
lemma fU {K : Type u} [Field K] {n : ℕ} (a : PermInversionAlgebra K n) : spMul K
  (@permInvSet n) (permBasis K 1) a = a := by
  have o := aq n; rw [permBasis, b5 a, map_sum]; refine sum_congr rfl fun π _ =>
    ?_; rw [MS, aN (ak n) 1 π π (by simp [o]) (by simp [o])]
  simp [shuffleSign, shuffleInv, o]
lemma fV {K : Type u} [Field K] {n : ℕ} (a : PermInversionAlgebra K n) : spMul K
  (@permInvSet n) a (permBasis K 1) = a := by
  have o := aq n; rw [permBasis, b5 a, map_sum]; refine (LU ..).trans (sum_congr rfl fun π _ => ?_)
  rw [MS, LS, aN (ak n) π 1 π
    (by simp [o]) (by simp [o])]; simp [shuffleSign, shuffleInv, o]
noncomputable instance instRingPermInvAlg (K : Type u) [Field K] (n : ℕ) : Ring
  (PermInversionAlgebra K n) :=
  let M := spMul K (@permInvSet n)
  { (inferInstance : AddCommGroup (PermInversionAlgebra K n)) with
    mul := fun a b => M a b, one := permBasis K 1, one_mul := fU
    mul_one := fV, mul_assoc := fT, mul_zero := fun _ => map_zero _
    zero_mul := LinearMap.congr_fun (map_zero M), left_distrib := fun _ => map_add _
    right_distrib := fun a b => LinearMap.congr_fun (map_add M a b) }
noncomputable instance instAlgebraPermInvAlg (K : Type u) [Field K] (n : ℕ) :
    Algebra K (PermInversionAlgebra K n) := let M := spMul K (@permInvSet n); Algebra.ofModule'
  (fun r x => (LinearMap.congr_fun (M.map_smul r (spBasis K 1)) x).trans
    (congrArg (r • ·) (one_mul x)))
  fun r x => ((M x).map_smul r (spBasis K 1)).trans (congrArg (r • ·) (mul_one x))
def permInversionDeg (K : Type u) [Field K] (n p : ℕ) : Submodule K (PermInversionAlgebra K n) where
  carrier := {a | ∀ π, (permInvSet π).card ≠ p → a π = 0}
  add_mem' hx hy π h := add_zero (0 : K) ▸ congrArg₂ (· + ·) (hx π h) (hy π h)
  zero_mem' _ _ := rfl
  smul_mem' c {_} hx π h := mul_zero c ▸ congrArg (c * ·) (hx π h)
theorem permBasis_mul_eq {K : Type u} [Field K] {n : ℕ} (σ τ π : Perm (Fin n)) (hd : Disjoint
  (permInvSet σ) (permInvSet τ)) (hun : permInvSet σ ∪ permInvSet τ = permInvSet π) : permBasis K σ
  * permBasis K τ = (shuffleSign (permInvSet σ) (permInvSet τ) : K) • permBasis K π :=
  aN (ak n) σ τ π hd hun
theorem permBasis_mul_eq_zero {K : Type u} [Field K] {n : ℕ} (σ τ : Perm (Fin n)) (h : ¬
  (Disjoint (permInvSet σ) (permInvSet τ) ∧ ∃ π, permInvSet σ ∪ permInvSet τ = permInvSet π)) :
  permBasis K σ * permBasis K τ = 0 := b8 (ak n) σ τ h
theorem sln_cohomology_iso_permInversionAlgebra (K : Type u) [Field K] (n : ℕ) (hchar : ringChar K =
  0 ∨ n * (n ^ 2 - 1) / 24 < ringChar K) : Nonempty (GradedAlgEquiv K (permInversionDeg K n)
  (cohomologyDeg K (strictUpperTriangular K n))) :=
  have ⟨B, hBr, hB⟩ : ∃ B : Basis (yV n) K (strictUpperTriangular K n),
      (∀ A p, B.repr A p = A.1 p.1.1 p.1.2) ∧ ∀ p, (B p).1 = .single p.1.1 p.1.2 1 := by
    let B : Basis (yV n) K (strictUpperTriangular K n) := .ofEquivFun
      ⟨⟨⟨fun A p => A.1 p.1.1 p.1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
        fun f => ⟨.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else 0,
          fun _ _ h => dif_neg (NT h)⟩, fun A => SX <| Matrix.ext fun i j =>
          if h : i < j then dif_pos h else (dif_neg h).trans (A.2 i j (not_lt.1 h)).symm,
        fun _ => funext fun p => dif_pos p.2⟩
    refine ⟨B, fun _ _ => rfl, fun p => Matrix.ext fun i j => if h : i < j then by
      change B.repr (B p) (mkPosPair i j h) = _; rw [B.repr_self, Finsupp.single_apply,
        Matrix.single_apply]; exact if_congr (Subtype.ext_iff.trans Prod.ext_iff) rfl rfl
    else by rw [(B p).2 i j (not_lt.1 h), Matrix.single_apply,
      if_neg fun e : p.1.1 = i ∧ p.1.2 = j => h (e.1 ▸ e.2 ▸ p.2)]⟩
  let Tr := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}
  let e1 (s : Tr) := mkPosPair s.1.1 s.1.2.1 s.2.1
  let e2 (s : Tr) := mkPosPair s.1.2.1 s.1.2.2 s.2.2
  let e3 (s : Tr) := mkPosPair s.1.1 s.1.2.2 (s.2.1.trans s.2.2)
  have ca {u v : yV n} (h : u = v) : u.1.1 = v.1.1 := congrArg (·.1.1) h
  have cb {u v : yV n} (h : u = v) : u.1.2 = v.1.2 := congrArg (·.1.2) h
  have n1 (s : Tr) : e1 s ≠ e2 s := s.2.1.ne ∘ ca; have n2 (s : Tr) : e1 s ≠ e3 s := s.2.2.ne ∘ cb
  have n3 (s : Tr) : e2 s ≠ e3 s := s.2.1.ne' ∘ ca
  let E := a8 K (yV n); let ep := a5 K (ι := yV n); let io := a3 K (ι := yV n)
  have hD : ap B = -∑ s : Tr, ep (e1 s) ∘ₗ ep (e2 s) ∘ₗ io (e3 s) := by
    have sc (a b c : yV n) (h : a < b) : bP B a b c = if a.1.2 = b.1.1 ∧ c.1 = (a.1.1,
      b.1.2) then 1 else 0 := by
      have nb : b.1.2 ≠ a.1.1 := (((Prod.Lex.lt_iff.1 h).elim le_of_lt (·.1.le)).trans_lt b.2).ne'
      rw [bP, hBr]; change ((B a).1 * (B b).1 - (B b).1 * (B a).1) c.1.1 c.1.2 = _; rw [hB, hB]
      by_cases e : a.1.2 = b.1.1 <;> simp [e, nb, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, Matrix.single_apply, Prod.ext_iff, eq_comm]
    have lt (s : Tr) : e1 s < e2 s := Prod.Lex.lt_iff.2 (.inl s.2.1)
    rw [ap, neg_inj, sum_sigma', ← sum_filter_of_ne fun x hx h0 => show x.1.1.2 = x.2.1.1 from
      not_not.1 fun ne => h0 <| SZ fun c _ => by
        rw [sc x.1 x.2 c (fp (mem_sigma.1 hx).2), if_neg (ne ∘ And.left), zero_smul]]
    refine (sum_bij (fun s _ => (⟨e1 s, e2 s⟩ : Σ _ : yV n, yV n))
      (fun s _ => by simp [lt s]; rfl) (fun _ _ _ _ e => SX <| PX
        (congrArg (·.1.1.1) e) (PX (congrArg (·.1.1.2) e) (congrArg (·.2.1.2) e)))
      (fun ⟨⟨⟨i, j⟩, h1⟩, ⟨⟨_, k⟩, h2⟩⟩ h => by
        cases ((z1.1 h).2 : j = _); exact ⟨⟨(i, j, k), h1, h2⟩, MU _, rfl⟩)
      fun s _ => ?_).symm
    rw [sum_eq_single (e3 s) (fun c _ ne => by rw [sc _ _ _ (lt s), if_neg (ne <| SX ·.2),
      zero_smul]) (by simp), sc _ _ _ (lt s), if_pos ⟨rfl, rfl⟩, one_smul]
  have ⟨δ, hδ0⟩ : ∃ δ : a8 K (yV n) →ₗ[K] E,
      ∀ w, δ w = -∑ s : Tr, ep (e3 s) (io (e2 s) (io (e1 s) w)) :=
    ⟨-∑ s : Tr, ep (e3 s) ∘ₗ io (e2 s) ∘ₗ io (e1 s), fun _ => by simp only [LN, LU, LC]⟩
  have hδ (p v) (hv : aw K (p + 1) v = v) : aw K p (δ v) = δ v := by
    rw [dD v]; simp only [map_sum, MS]; simp only [hδ0, map_neg, map_sum]
    refine sum_congr rfl fun S _ => if hS : S.card = p + 1 then congrArg (v S • -·)
      (sum_congr rfl fun s _ => ?_) else by
        simp [show v S = 0 by simpa [aw, hS] using (congrFun hv S).symm]
    simp only [ep, io, ag]; split_ifs with a <;> [simp only [map_smul, ag];
      simp]; split_ifs with b <;> [simp only [map_smul, aB]; simp]
    split_ifs with g <;> [simp; rw [map_smul]]; refine congrArg (_ • _ • _ • ·) <| funext fun V =>
      ?_
    set T := insert (e3 s) ((S.erase (e1 s)).erase (e2 s)); have := card_pos.2 ⟨_, b⟩
    have : T.card = p := by
      rw [CN g, CE b, CE a] at *; omega
    dsimp [aw, O]; split_ifs <;> first | rfl | (subst_vars; contradiction)
  have hl (S : Finset (yV n)) : ap B (δ (O K S)) + δ (ap B (O K S)) =
    (tripleDefect S : K) • O K S := by
    set v := O K S; obtain ⟨H, hH⟩ : ∃ H : yV n → yV n → yV n → yV n → E,
      ∀ a b c d, H a b c d = ep a (ep b (io c (io d v))) := ⟨_, fun _ _ _ _ => rfl⟩
    have ia (q) [Decidable q] (x y : E) : (if q then x + y else 0) = (if q then x else 0) +
        if q then y else 0 := by split_ifs <;> [rfl; exact (A0 0).symm]
    have is (q) [Decidable q] (x y : E) : (if q then x - y else 0) = (if q then x else 0) -
        if q then y else 0 := by split_ifs <;> [rfl; exact (sub_zero 0).symm]
    let Q4 := {q : Fin n × Fin n × Fin n × Fin n //
      q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2}
    let m1 (q : Q4) : Tr := ⟨(q.1.1, q.1.2.1, q.1.2.2.1), q.2.1, q.2.2.1⟩
    let m2 (q : Q4) : Tr := ⟨(q.1.1, q.1.2.1, q.1.2.2.2), q.2.1, q.2.2.1.trans q.2.2.2⟩
    let m3 (q : Q4) : Tr := ⟨(q.1.1, q.1.2.2.1, q.1.2.2.2), q.2.1.trans q.2.2.1, q.2.2.2⟩
    let m4 (q : Q4) : Tr := ⟨(q.1.2.1, q.1.2.2.1, q.1.2.2.2), q.2.2.1, q.2.2.2⟩
    have qb (P : Tr → Tr → Prop) [∀ s t, Decidable (P s t)] (f : Q4 → Tr × Tr)
        (hf : ∀ q, P (f q).1 (f q).2) (g : ∀ x : Tr × Tr, P x.1 x.2 → Q4)
        (l : ∀ q, g (f q) (hf q) = q) (r : ∀ x h, f (g x h) = x) (F : Tr → Tr → E) :
        (∑ s, ∑ t, if P s t then F s t else 0) = ∑ q, F (f q).1 (f q).2 := by
      rw [← sum_product', univ_product_univ, ← sum_filter]
      exact (sum_bij (fun q _ => f q) (fun q _ => ee (hf q)) (fun a _ b _ e => by
          rw [← l a, ← l b]
          exact (show ∀ h, g (f a) h = g (f b) (hf b) by rw [e]; exact fun _ => rfl) (hf a))
        (fun x h => ⟨g x (z1.1 h).2, MU _, r x _⟩) fun _ _ => rfl).symm
    have ps (k : Tr → yV n) (g : Tr → Fin n) (F : Tr → Tr → E) (ir : ∀ s t, k s = k t → g s = g
      t → s = t) : (∑ s, ∑ t, if s ≠ t ∧ k s = k t then F s t else 0) = ∑ s, ∑ t, if g s < g t ∧ k s
      = k t then F s t + F t s else 0 := by
      have p (s t) : (if s ≠ t ∧ k s = k t then F s t else 0) = (if g s < g t ∧ k s = k t then F s t
        else 0) + if g t < g s ∧ k t = k s then F s t else 0 := by
        by_cases h : k s = k t; swap; · simp [h, eq_comm (a := k t)]
        rcases lt_trichotomy (g s) (g t) with l | e | l
        · simp [l, not_lt.2 l.le, h, show s ≠ t from (l.ne <| · ▸ rfl)]
        · simp [ir s t h e]
        · rw [h]; simp [l, not_lt.2 l.le, show s ≠ t from (l.ne' <| · ▸ rfl)]
      simp_rw [p, sum_add_distrib]; rw [sum_comm (f := fun s t => if g t < g s ∧ _ then _ else 0)]
      simp_rw [← sum_add_distrib, ← ia]
    have te {a b : Tr} (x : a.1.1 = b.1.1) (y : a.1.2.1 = b.1.2.1) (z : a.1.2.2 = b.1.2.2) :
        a = b := SX (PX x (PX y z))
    obtain ⟨G, hG0⟩ : ∃ G : Tr → Tr → E, ∀ s t, G s t =
        ep (e1 s) (ep (e2 s) (io (e3 s) (ep (e3 t) (io (e2 t) (io (e1 t) v))))) +
        ep (e3 t) (io (e2 t) (io (e1 t) (ep (e1 s) (ep (e2 s) (io (e3 s) v))))) :=
      ⟨_, fun _ _ => rfl⟩
    have cm (x y w) : io x (ep y w) = (if y = x then w else 0) - ep y (io x w) :=
      eq_sub_of_add_eq' (cv y x w)
    have ci (x a b w) : io x (ep a (ep b w)) = (if a = x then ep b w else 0) - (if b = x then ep a w
      else 0) + ep a (ep b (io x w)) := by
      simp only [cm, map_sub, apply_ite (ep a), MZ]; abel
    have hG (s t) : G s t = (if e3 s = e3 t then H (e1 s) (e2 s) (e2 t) (e1 t) else 0) - (if
      e2 s = e2 t then H (e3 t) (e1 s) (e1 t) (e3 s) else 0) + (if e2 s = e1 t then H (e3
      t) (e1 s) (e2 t) (e3 s) else 0) + (if e1 s = e2 t then H (e3 t) (e2 s) (e1 t) (e3 s)
      else 0) - (if e1 s = e1 t then H (e3 t) (e2 s) (e2 t) (e3 s) else 0) + if s = t then ep
      (e3 s) (io (e3 s) v) else 0 := by
      rw [hG0]; simp only [hH]; rw [cm (e3 s) (e3 t), ci (e1 t)]
      simp only [MD, map_sub, apply_ite (ep _), apply_ite (io _), MZ]
      rw [ci (e2 t), cm (e2 t), cm (e2 t), bf (e2 s) (e3 t), (ep (e1 s)).map_neg, bf (e1 s) (e3 t),
        neg_neg, aP (e3 s) (e2 t), aP (e3 s) (e1 t)]
      simp only [MD, map_sub, map_neg, neg_neg, apply_ite (ep _), MZ, is, ← ite_and,
        eq_comm (a := e3 t), if_neg (fun ⟨b, a⟩ => lt_asymm s.2.1 ((ca b : s.1.2.1 = _).trans_lt
        (t.2.1.trans_eq (ca a).symm)) : ¬(e2 s = e1 t ∧ e1 s = e2 t)), show e1 s = e1 t ∧ e2 s = e2
        t ↔ s = t from
          ⟨fun ⟨a, b⟩ => te (ca a) (cb a) (cb b), (· ▸ ⟨rfl, rfl⟩)⟩]
      by_cases e : s = t <;> [rw [← e]; skip] <;> simp only [e, ↓reduceIte] <;> abel
    have jc : (∑ s, ∑ t, if s ≠ t then G s t else 0) = 0 := by
      have p2 {s t} : s ≠ t ∧ e2 s = e1 t ↔ e2 s = e1 t :=
        and_iff_right_of_imp fun p e => t.2.1.ne' (ca (e ▸ p))
      simp only [hG, ia, is, ← ite_and, SA, sum_sub_distrib,
        show ∀ s t : Tr, ¬(s ≠ t ∧ s = t) by tauto, ↓reduceIte, A0, p2,
        show ∀ s t, s ≠ t ∧ e1 s = e2 t ↔ e2 t = e1 s from fun _ _ => (and_congr ne_comm
          eq_comm).trans p2]
      rw [sum_comm (f := fun s t => if e2 t = e1 s then _ else 0),
        ps e3 (·.1.2.1) _ fun _ _ p e => te (ca p) e (cb p),
        qb _ (fun q => (m2 q, m3 q)) (fun q => ⟨q.2.2.1, rfl⟩) (fun x h => ⟨(x.1.1.1, x.1.1.2.1,
          x.2.1.2.1, x.2.1.2.2), x.1.2.1, h.1, x.2.2.2⟩) (fun _ => rfl) (fun _ ⟨_, p⟩ => PX
          (te rfl rfl (cb p).symm) (te (ca p) rfl rfl)),
        ps e2 (·.1.1) _ fun _ _ p e => te e (ca p) (cb p),
        qb _ (fun q => (m3 q, m4 q)) (fun q => ⟨q.2.1, rfl⟩)
          (fun x h => ⟨(x.1.1.1, x.2.1.1, x.2.1.2.1, x.2.1.2.2), h.1, x.2.2.1, x.2.2.2⟩)
          (fun _ => rfl) (fun _ ⟨_, p⟩ => PX (te rfl (ca p).symm (cb p).symm) rfl),
        add_assoc, ← SA]; simp_rw [← sum_add_distrib, ← ia]
      let q4 (x : Tr × Tr) := (x.1.1.1, x.1.1.2.1, x.1.1.2.2, x.2.1.2.2)
      rw [qb _ (fun q => (m1 q, m4 q)) (fun _ => rfl) (fun x h => ⟨q4 x, x.1.2.1, x.1.2.2,
          (cb h : x.1.1.2.2 = _).trans_lt x.2.2.2⟩) (fun _ => rfl) (fun _ p => PX rfl
          (te (ca p) (cb p) rfl)), ps e1 (·.1.2.2) _ fun _ _ p e => te (ca p) (cb p) e,
        qb _ (fun q => (m1 q, m2 q)) (fun q => ⟨q.2.2.2, rfl⟩) (fun x h => ⟨q4 x, x.1.2.1, x.1.2.2,
          h.1⟩) (fun _ => rfl) (fun _ ⟨_, p⟩ => PX rfl (te (ca p) (cb p) rfl))]
      rw [← sum_sub_distrib, ← SA, ← sum_sub_distrib]; refine SZ fun q _ => ?_
      let jl := e2 (m2 q); let ik := e3 (m1 q); let ij := e1 (m1 q)
      simp only [hH]; dsimp only [m1, m2, m3, m4, e1, e2, e3, ep, io] at *
      rw [bf jl ij, bf jl ik, aP jl ik, aP ij jl]; simp only [map_neg]; abel
    have jd : ap B (δ v) + δ (ap B v) = ∑ s, G s s := by
      simp only [hD, hδ0, LN, map_neg, LU, map_sum, sum_neg_distrib, neg_neg, LC]
      rw [← SA]; simp_rw [← sum_add_distrib]
      rw [sum_comm, sum_congr rfl fun s _ => sum_congr rfl fun t _ => (hG0 s t).symm.trans
        (show G s t = (if s = t then G s s else 0) + if s ≠ t then G s t else 0 by
          by_cases e : s = t <;> [rw [← e, if_pos rfl, if_neg (not_not.mpr rfl), A0];
            rw [if_neg e, if_pos e, zero_add]])]
      simp only [SA, sum_ite_eq, MU, ↓reduceIte, jc, A0]
    rw [jd, show (tripleDefect S : K) • v = ∑ s : Tr, (if e1 s ∈ S ∧ e2 s ∈ S ∧ e3 s ∉ S ∨
        e3 s ∈ S ∧ e1 s ∉ S ∧ e2 s ∉ S then (1 : K) else 0) • v by
      simp only [tripleDefect, card_filter, Nat.cast_sum, sum_smul]
      rw [← sum_filter_of_ne fun t _ h => show t.1 < t.2.1 ∧ t.2.1 < t.2.2 from
        not_not.1 fun n => h (by simp [dif_neg n])]
      exact (sum_bij (fun s _ => s.1) (fun s _ => ee s.2) (fun _ _ _ _ => SX) (fun t h =>
        ⟨⟨t, (z1.1 h).2⟩, MU _, rfl⟩)
        fun s _ => by simp [dif_pos s.2, e1, e2, e3]).symm]
    refine sum_congr rfl fun s _ => ?_
    simp only [hG, hH, ↓reduceIte, if_neg (n1 s).symm, if_neg (n1 s), ep, io, v, du,
      c9 (n1 s), c9 (n2 s).symm, c9 (n3 s).symm]
    by_cases a : e1 s ∈ S <;> by_cases b : e2 s ∈ S <;> by_cases c : e3 s ∈ S <;>
      simp only [a, b, c, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_self, and_false,
        false_and, or_self, or_false, false_or, one_smul, zero_smul, A0, zero_add, sub_zero,
        zero_sub, sub_self, neg_add_cancel]
  have hk (S : Finset (yV n)) : (tripleDefect S : K) = 0 ↔ ∃ π, permInvSet π = S :=
    ⟨fun h => ((zP S).1 <| (jb S).1 <|
      hchar.elim (fun h0 => zero_dvd_iff.1 (h0 ▸ (CharP.cast_eq_zero_iff K _ _).1 h))
        (Nat.eq_zero_of_dvd_of_lt ((ringChar.spec K _).1 h) <| (tripleDefect_le S).trans_lt ·)
      ).exists, fun ⟨π, h⟩ => by
        simp [(jb S).2 (h ▸ a6 π)]⟩
  have ho (π) : ap B (O K (permInvSet π)) = 0 := by
    simp only [hD, LN, neg_eq_zero, LU, LC]
    refine SZ fun s _ => if g : e3 s ∈ permInvSet π then ?_ else
      by simp [io, ag, g]
    rcases (a6 π).2 _ _ _ s.2.1 s.2.2 g with a | b
    · by_cases b' : e2 s ∈ (permInvSet π).erase (e3 s) <;>
        simp [ep, io, ag, aB, g, z4.2 ⟨n2 s, a⟩, b']
    · simp [ep, io, ag, aB, g, z4.2 ⟨n3 s, b⟩]
  have ⟨ev, hb, h1, hm⟩ := dy B (@permInvSet n) (ak n) 1
    (aq n) δ hδ (tripleDefect ·) hl hk ho
  have hz := zW (M := strictUpperTriangular K n) (fun π => (permInvSet π).card) ev
    fun π => (hb π).elim fun c e => ⟨cohomologyMk ⟨_, c⟩, e⟩
  ⟨⟨.ofLinearEquiv ev h1 hm, fun p a => ⟨(hz p a).mp, (hz p a).mpr⟩⟩⟩
open Relation
def IsIntervalPerm {r : ℕ} (σ : Perm (Fin r)) (a b : ℕ) : Prop := ∃ c : ℕ, ∀ i : Fin r, (a ≤
  i.1 ∧ i.1 < b) ↔ (c ≤ (σ i).1 ∧ (σ i).1 < c + (b - a))
def IsSimplePerm {r : ℕ} (σ : Perm (Fin r)) : Prop := 2 ≤ r ∧ ∀ a b : ℕ, a < b → b ≤ r →
  IsIntervalPerm σ a b → b - a = 1 ∨ b - a = r
private abbrev yK := @IsSimplePerm
noncomputable instance instDecidableIsSimplePerm {r : ℕ} (σ : Perm (Fin r)) : Decidable
  (IsSimplePerm σ) := Classical.propDecidable _
noncomputable def simplePermCount (r : ℕ) : ℕ := ((Finset.univ : Finset (Perm (Fin r))).filter
  IsSimplePerm).card
def permRev {r : ℕ} (σ : Perm (Fin r)) : Perm (Fin r) :=
  let f (k : Fin r) : Fin r :=
    ⟨r - 1 - k.1, (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt k.2) Nat.one_pos)⟩
  let g (k : Fin r) := Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt k.2)); σ.trans ⟨f, f, g, g⟩
private lemma j9 {r p q u w : ℕ} {σ : Perm (Fin r)} (a : p < q) (qr : q ≤ r) (b : w ≤ r)
  (h : ∀ z, (p ≤ z.1 ∧ z.1 < q) ↔ (u ≤ (σ z).1 ∧ (σ z).1 < w)) : IsIntervalPerm σ p q := by
  have : q - p = w - u := by
    rw [← j5 qr, ← j5 b, ← card_map σ.toEmbedding]
    exact congrArg card (ext fun z => by simpa using (h (σ.symm z)).trans (by simp))
  have := (h ⟨p, a.trans_le qr⟩).1 ⟨le_rfl, a⟩; exact ⟨u, fun z => (h z).trans (by omega)⟩
private lemma aH {r : ℕ} {σ : Perm (Fin r)} (h : yK σ) :
  yK (permRev σ) := ⟨h.1, fun a b ab br ⟨c, hc⟩ =>
  h.2 a b ab br <| j9 (u := r - (c + (b - a))) ab br (r.sub_le c) fun i => (hc i).trans <| by
    simp only [permRev, Equiv.trans_apply, Equiv.coe_fn_mk]; have := (σ i).2; omega⟩
private lemma dP {r : ℕ} (hr : 2 ≤ r) (σ : Perm (Fin r)) : permRev σ ≠ σ :=
  fun e => by
    have := congrArg (fun τ : Perm _ => (τ (σ.symm ⟨0, by omega⟩)).1) e
    simp only [permRev, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk] at this; omega
lemma dC (σ : Perm (Fin 2)) : IsSimplePerm σ := ⟨le_rfl, by omega⟩
private lemma bC (σ : Perm (Fin 3)) : ¬ yK σ := fun ⟨_, h⟩ => by
  have ne (i j : Fin 3) : i ≠ j → (σ i).1 ≠ (σ j).1 := Fin.val_ne_of_ne ∘ σ.injective.ne
  have := ne 0 1 nofun; have := ne 0 2 nofun; have := ne 1 2 nofun
  have := (σ 0).2; have := (σ 1).2; have := (σ 2).2
  exact (if _ : (σ 2).1 = 1 then h 1 3 (by omega) le_rfl ⟨min (σ 1).1 1, fun i => by
      fin_cases i <;> dsimp <;> omega⟩ else h 0 2 (by omega) (by omega)
    ⟨min (σ 0).1 (σ 1).1, fun i => by fin_cases i <;> dsimp <;> omega⟩).elim (by omega) (by omega)
theorem simplePermCount_three : simplePermCount 3 = 0 :=
  card_eq_zero.2 <| filter_eq_empty_iff.2 fun σ _ => bC σ
private lemma bA {r : ℕ} (hr : 4 ≤ r) {σ : Perm (Fin r)} (h : yK σ)
  : σ ≠ 1 := fun e => by have := h.2 0 2 (by omega) (by omega) ⟨0, by simp [e]⟩; omega
open scoped Classical in
private lemma ds {V : Type*} [Fintype V] (E A : V → V → Prop) (Esym : ∀ x y,
  E x y → E y x) (Eirr : ∀ x, ¬ E x x) (Asym : ∀ x y, A x y → A y x) (Asub : ∀ x y, A x y → E x y)
  (jc : ∀ M : Finset V, 2 ≤ M.card → M.card < Fintype.card V → ¬ ∀ z, z ∉ M → (∀ m ∈ M, E z m) ∨
  (∀ m ∈ M, ¬ E z m)) (je : ∀ u x y, x ≠ y → E u x → E u y → ¬ E x y → (A u x ↔ A u y)) (jd : ∃ x
  y, A x y) (jf : ∃ x y, E x y ∧ ¬ A x y) : False :=
  let d (W : Finset V) (a b) := a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ ¬ E a b
  let f (W : Finset V) : Finset V := {u | u ∉ W ∧ ∀ w ∈ W, E u w}
  (by
  obtain ⟨W, hW, mx⟩ := ({W : Finset V | W.Nonempty ∧ (∀ x ∈ W, ∀ y ∈ W, ReflTransGen (d W) x y)
    ∧ (f W).Nonempty} : Finset _).exists_max_image card <| let ⟨x, y, h⟩ := jd
    have e := Asub x y h; ⟨{x}, ee ⟨⟨x, by simp⟩, fun _ a _ b => by rw [z6.1 a, z6.1 b], y,
      ee ⟨notMem_singleton.2 (Eirr x <| · ▸ e), by simp [Esym x y e]⟩⟩⟩
  obtain ⟨⟨w0, m0⟩, wc, v, vS⟩ := fp hW; have k := (fp vS).2
  have mo {w} (hw : w ∈ W) : A v w ↔ A v w0 := (wc w0 m0 w hw).rec .rfl fun _ h ih =>
    (je v _ _ h.2.2.1 (k _ h.1) (k _ h.2.1) h.2.2.2).symm.trans ih
  have get (R : V → V → Prop) (Rs : ∀ x y, R x y → R y x) (Re : ∀ x y, R x y → E x y) (Rp : ∀ u x y,
    x ≠ y → R u x → E u y → ¬ E x y → R u y) (hn : ∃ x y, R x y) (hd : ∀ w ∈ W, ¬ R v w) : ∃ y ∈ f
    W, y ≠ v := by
    obtain ⟨x, y, r0⟩ := hn; let C : Finset V := {u | ReflTransGen R x u}
    have hC : C = univ := not_not.1 fun ne => jc C (one_lt_card.2 ⟨x, ee .refl, y,
      ee (.single r0), (Eirr x <| · ▸ Re x y r0)⟩) (card_lt_card (ssubset_univ_iff.2 ne))
      fun z j => by
        have s {a b} (ca : ReflTransGen R x a) (r : R a b) (za : E z a) : E z b := not_not.1
          fun n => j <| ee <| ca.tail <| Rp _ _ z (j <| ee <| · ▸ ca.tail r) r (Esym _ _ za)
            (mt (Esym _ _) n)
        have eq {m} (hm : m ∈ C) : E z m ↔ E z x := (fp hm).rec .rfl fun h1 h2 ih =>
          ⟨ih.1 ∘ s (h1.tail h2) (Rs _ _ h2), s h1 h2 ∘ ih.2⟩
        exact (em (E z x)).imp (fun h _ m => (eq m).2 h) fun h _ m => mt (eq m).1 h
    obtain ⟨u, c⟩ : ∃ u, R v u := by
      cases fp (hC.symm ▸ MU v : v ∈ C) with
      | refl => exact ⟨y, r0⟩ | tail _ h => exact ⟨_, Rs _ _ h⟩
    exact ⟨u, ee ⟨(hd u · c), fun w hw => not_not.1 fun n =>
      hd w hw (Rp v u w (fun e => hd u (e ▸ hw) c) c (k w hw) n)⟩, (Eirr v <| · ▸ Re v u c)⟩
  obtain ⟨y, yS, yv⟩ := if ha : A v w0 then get (fun x y => E x y ∧ ¬ A x y)
    (fun _ _ h => ⟨Esym _ _ h.1, mt (Asym _ _) h.2⟩) (fun _ _ => And.left)
    (fun u x y h r e n => ⟨e, mt (je u x y h r.1 e n).2 r.2⟩) jf fun _ w => (·.2 ((mo w).2 ha))
    else get A Asym Asub (fun u x y h r e n => (je u x y h (Asub u x r) e n).1 r) jd
      fun _ w => mt (mo w).1 ha
  refine jc (f W) (one_lt_card.2 ⟨y, yS, v, vS, yv⟩) (card_lt_card (ssubset_univ_iff.2
    fun e => (fp (e.symm ▸ MU w0 : w0 ∈ f W)).1 m0)) fun z j => if zW : z ∈ W then
      .inl fun u c => Esym _ _ ((fp c).2 z zW) else .inr fun u c uz => ?_
  obtain ⟨w1, m1, nz⟩ : ∃ w ∈ W, ¬ E z w :=
    not_not.1 fun h => j <| ee ⟨zW, fun w hw => not_not.1 (h ⟨w, hw, ·⟩)⟩
  have t {a} (h : a ∈ W) : a ∈ insert z W := mem_insert_of_mem h
  have p {a} (ha : a ∈ insert z W) : ReflTransGen (d (insert z W)) z a := (z5.1 ha).elim
    (· ▸ .refl) fun h => .head ⟨by simp, t m1, (zW <| · ▸ m1), nz⟩
      (@ReflTransGen.mono _ _ _ (fun _ _ q => ⟨t q.1, t q.2.1, q.2.2⟩) _ _ (wc w1 m1 a h))
  have sy {x y} (g : ReflTransGen (d (insert z W)) x y) : ReflTransGen (d (insert z W)) y x :=
    g.rec .refl fun _ q ih => .head ⟨q.2.1, q.1, q.2.2.1.symm, mt (Esym _ _) q.2.2.2⟩ ih
  exact (CN zW ▸ mx (insert z W) (ee ⟨⟨z, by simp⟩,
    fun _ a _ b => (sy (p a)).trans (p b), u, ee ⟨by simp [show u ≠ z from (Eirr u <| · ▸ uz),
      (fp c).1], fun _ h => (z5.1 h).elim (· ▸ Esym _ _ uz) ((fp c).2 _)⟩⟩)).not_gt
    W.card.lt_succ_self)
private lemma aQ {r : ℕ} (hr : 4 ≤ r) {σ : Perm (Fin r)} (hσ :
  yK σ) (M : Finset (Fin r)) (je : 2 ≤ M.card) (jd : M.card < r) :
    let E : Fin r → Fin r → Prop := fun x y => (x < y ∧ σ y < σ x) ∨ (y < x ∧ σ x < σ y)
    ¬ ∀ z, z ∉ M → (∀ m ∈ M, E z m) ∨ (∀ m ∈ M, ¬ E z m) :=
  fun h0 =>
  let f (τ : Perm (Fin r)) (x y) := x < y ∧ τ y < τ x ∨ y < x ∧ τ x < τ y
  have ne : M.Nonempty := card_pos.1 (by omega); let N := M.image σ
  let i0 := ne.image σ; let a := M.min' ne; let b := M.max' ne
  let c := N.min' i0; let d := N.max' i0; have g := M.min'_mem ne; have k := M.max'_mem ne
  have im {x} (h : x ∈ M) : c ≤ σ x ∧ σ x ≤ d := let p := z7 σ h; ⟨N.min'_le _ p, N.le_max' _ p⟩
  have ⟨x, hx, jc⟩ := exists_mem_ne je a
  have ab : a.1 < b.1 := ((M.min'_le x hx).lt_of_ne jc.symm).trans_le (M.le_max' x hx)
  have bx (z) : (a ≤ z ∧ z ≤ b) ↔ (c ≤ σ z ∧ σ z ≤ d) := ⟨fun ⟨az, zb⟩ =>
    if hz : z ∈ M then im hz else
      let s := az.lt_of_ne (hz <| · ▸ g); let t := zb.lt_of_ne (hz <| ·.symm ▸ k)
      (h0 z hz).elim (fun h => ⟨(im k).1.trans ((h b k).resolve_right (lt_asymm t ·.1)).2.le,
        ((h a g).resolve_left (lt_asymm s ·.1)).2.le.trans (im g).2⟩) fun h =>
        ⟨(im g).1.trans (not_lt.1 (h a g <| .inr ⟨s, ·⟩)),
         (not_lt.1 (h b k <| .inl ⟨t, ·⟩)).trans (im k).2⟩,
    fun ⟨cz, zd⟩ => not_not.1 fun hn => by
      have hz : z ∉ M := fun m => hn ⟨M.min'_le z m, M.le_max' z m⟩
      obtain ⟨u, hu, eu⟩ := z3.1 (N.min'_mem i0); obtain ⟨w, hw, ew⟩ := z3.1 (N.max'_mem i0)
      have s := (eu.symm ▸ cz : σ u ≤ σ z).lt_of_ne (hz <| σ.injective · ▸ hu)
      have t := (ew.symm ▸ zd : σ z ≤ σ w).lt_of_ne (hz <| σ.injective ·.symm ▸ hw)
      rcases (lt_or_ge z a).imp_right (fun p => lt_of_not_ge fun q => hn ⟨p, q⟩) with l | l <;>
        rcases h0 z hz with h | h
      exacts [(h w hw).elim (lt_asymm t ·.2) (lt_asymm (l.trans_le (M.min'_le w hw)) ·.1),
        h u hu (.inl ⟨l.trans_le (M.min'_le u hu), s⟩),
        (h u hu).elim (lt_asymm ((M.le_max' u hu).trans_lt l) ·.1) (lt_asymm s ·.2),
        h w hw (.inr ⟨(M.le_max' w hw).trans_lt l, t⟩)]⟩
  have := (hσ.2 a.1 (b.1 + 1) (by omega) b.2 (j9 (by omega) b.2 d.2 fun z => by
    simpa only [Fin.le_def, Nat.lt_succ_iff] using bx z)).resolve_left (by omega)
  let r0 : Fin r := ⟨0, by omega⟩; let r1 : Fin r := ⟨r - 1, by omega⟩
  have m0 : r0 ∈ M := (FX (by omega : a.1 = 0) : a = r0) ▸ g
  have mr : r1 ∈ M := (FX (by omega : b.1 = r - 1) : b = r1) ▸ k
  have bd {x} (hx : x ∉ M) : r0 < x ∧ x < r1 :=
    ⟨Fin.lt_def.2 (Nat.pos_of_ne_zero fun e => hx ((FX e : x = r0) ▸ m0)), Fin.lt_def.2
      ((Nat.le_sub_one_of_lt x.2).lt_of_ne fun e => hx ((FX e : x = r1) ▸ mr))⟩
  have cn : (univ \ M).Nonempty := card_pos.1 (by simp [card_sdiff, jd])
  let v := (univ \ M).max' cn; have nv : v ∉ M := (mem_sdiff.1 (max'_mem _ cn)).2
  have ⟨z0, z1⟩ := bd nv
  have kl (τ) (hτ : yK τ) (hm : ∀ z ∉ M, (∀ m ∈ M, f τ z m) ∨ ∀ m ∈ M, ¬ f τ z m) (ha :
    ∀ m ∈ M, f τ v m) : False := by
    have g1 {m} (h : m ∈ M) (l : v < m) := ((ha m h).resolve_right (lt_asymm l ·.1)).2
    have g0 {m} (h : m ∈ M) (l : m < v) := ((ha m h).resolve_left (lt_asymm l ·.1)).2
    have bt {i j} (hi : i ≤ v) (hj : v < j) : τ j < τ i := by
      have jM := not_not.1 fun h => (le_max' _ j (mem_sdiff.2 ⟨MU _, h⟩)).not_gt hj
      exact if iM : i ∈ M then (g1 jM hj).trans (g0 iM (hi.lt_of_ne (nv <| · ▸ iM)))
        else (hm i iM).elim (fun h => ((h j jM).resolve_right (lt_asymm (hi.trans_lt hj) ·.1)).2)
          fun h => False.elim <| ((g1 mr z1).trans (g0 m0 z0)).not_gt <|
            (not_lt.1 (h r0 m0 <| .inr ⟨(bd iM).1, ·⟩)).trans_lt
              ((not_lt.1 (h r1 mr <| .inl ⟨(bd iM).2, ·⟩)).lt_of_ne (τ.injective.ne (bd iM).2.ne))
    obtain ⟨j, hj, mj⟩ := ({j | v < j} : Finset _).exists_max_image τ ⟨r1, ee z1⟩
    have := hτ.2 0 (v.1 + 1) v.1.succ_pos v.2 <| j9 v.1.succ_pos v.2 le_rfl
      (u := (τ j).1 + 1) fun x => by
        simp only [Nat.zero_le, true_and, Nat.lt_succ_iff, (τ x).2, and_true]
        exact ⟨(bt · (fp hj)), fun h => not_lt.1 (not_le_of_gt h <| mj x <| ee ·)⟩
    have : 0 < v.1 := z0; have : v.1 < r - 1 := z1; omega
  have rv (x y) (h : x ≠ y) : f (permRev σ) x y ↔ ¬ f σ x y := by
    have := Fin.val_ne_of_ne (σ.injective.ne h); have := Fin.val_ne_of_ne h
    have := (σ x).2; have := (σ y).2
    simp only [f, permRev, Equiv.trans_apply, Equiv.coe_fn_mk, Fin.lt_def]; omega
  (h0 v nv).elim (kl σ hσ h0) fun n => kl (permRev σ) (aH hσ) (fun z
    hz => (h0 z hz).symm.imp (fun p m hm => (rv z m (hz <| · ▸ hm)).2 (p m hm)) fun p m hm q =>
      (rv z m (hz <| · ▸ hm)).1 q (p m hm)) fun m hm => (rv v m (nv <| · ▸ hm)).2 (n m hm)
structure GenIndex (n : ℕ) where
  arity : ℕ
  cut : Fin (arity + 1) → Fin (n + 1)
  cut_strictMono : StrictMono cut
  quot : Perm (Fin arity)
  quot_simple : IsSimplePerm quot
  quot_ne_one : quot ≠ 1
private abbrev yX := @GenIndex
private abbrev yC := @GenIndex.cut_strictMono
private lemma cP {n : ℕ} {g h : yX n} (ha : g.arity = h.arity)
  (hc : ∀ i, g.cut i = h.cut (i.cast (congrArg (· + 1) ha)))
  (a : ∀ i, (g.quot i).1 = (h.quot (i.cast ha)).1) : g = h := by
  cases g; cases h; cases ha; congr; exacts [funext hc, Equiv.ext (Fin.ext <| a ·)]
private lemma dQ {n : ℕ} (g : yX n) (k : Fin (g.arity + 1)) :
  k.1 ≤ (g.cut k).1 := by obtain ⟨m, a⟩ := k; induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact (ih (Nat.lt_of_succ_lt a)).trans_lt (yC g m.lt_succ_self)
lemma fk {n : ℕ} (g : GenIndex n) : g.arity < n + 1 := (dQ g (.last
  _)).trans_lt (g.cut (.last _)).2
lemma fb (n : ℕ) (lt : ∀ g : GenIndex n, g.arity < n + 1) : Injective fun g :
  GenIndex n => (⟨⟨g.arity, lt g⟩, g.cut, g.quot⟩ : Σ r : Fin (n + 1), (Fin (r.1 + 1) → Fin (n + 1))
  × Perm (Fin r.1)) := by
  rintro ⟨a, _, _, _, _, _⟩ ⟨b, _, _, _, _, _⟩ h; cases (congrArg (·.1.1) h : a = b)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2); rfl
lemma fc (n : ℕ) : Injective fun g : GenIndex n => toLex (g.arity, toLex
  (List.ofFn (fun i => (g.cut i).1), List.ofFn (fun i => (g.quot i).1))) :=
  fun g h e => by
    obtain ⟨ha, p⟩ := Prod.mk.inj (ofLex.injective e); cases g; cases h; cases (ha : _ = _)
    obtain ⟨c, q⟩ := Prod.mk.inj (ofLex.injective p)
    exact cP rfl (Fin.ext <| congrFun (List.ofFn_injective c) ·)
      (congrFun (List.ofFn_injective q))
instance instLinearOrderGenIndex (n : ℕ) : LinearOrder (GenIndex n) :=
  LinearOrder.lift' _ (fc n)
noncomputable instance instFintypeGenIndex (n : ℕ) : Fintype (GenIndex n) := .ofInjective _
  (fb n fk)
def genInvSet {n : ℕ} (g : GenIndex n) : Finset (PosPair n) := univ.filter fun p => ∃ a b : Fin
  g.arity, a < b ∧ g.quot b < g.quot a ∧ (g.cut a.castSucc).1 ≤ p.1.1.1 ∧ p.1.1.1 < (g.cut a.succ).1
  ∧ (g.cut b.castSucc).1 ≤ p.1.2.1 ∧ p.1.2.1 < (g.cut b.succ).1
def genDeg {n : ℕ} (g : GenIndex n) : ℕ := (genInvSet g).card
lemma fW {n : ℕ} {c₀ c₁ c₂ : Fin (n + 1)} (h1 : c₀ < c₁) (h2 : c₁ < c₂) :
    StrictMono ![c₀, c₁, c₂] :=
  fun i j h => match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ => h1 | ⟨0, _⟩, ⟨2, _⟩ => h1.trans h2 | ⟨1, _⟩, ⟨2, _⟩ => h2
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨_, _⟩ =>
    absurd (mk_lt_mk.mp h) (by omega)
def blockGen {n : ℕ} (c₀ c₁ c₂ : Fin (n + 1)) (h01 : c₀ < c₁) (h12 : c₁ < c₂) : GenIndex n := ⟨2,
  ![c₀, c₁, c₂], fW h01 h12, Equiv.swap 0 1, dC _, fun h => Fin.zero_ne_one
  ((Equiv.swap_apply_left 0 1).symm.trans (Equiv.congr_fun h 0)).symm⟩
lemma gf {n : ℕ} (g : GenIndex n) : IsSimplePerm (if 4 ≤ g.arity then permRev g.quot else
  g.quot) ∧ (if 4 ≤ g.arity then permRev g.quot else g.quot) ≠ 1 := by
  split_ifs with h
  exacts [⟨aH g.quot_simple, bA h (aH
    g.quot_simple)⟩, ⟨g.quot_simple, g.quot_ne_one⟩]
def genRev {n : ℕ} (g : GenIndex n) : GenIndex n :=
  ⟨g.arity, g.cut, g.cut_strictMono, if 4 ≤ g.arity then permRev g.quot else g.quot,
    (gf g).1, (gf g).2⟩
open scoped Classical in
theorem card_genIndex (n : ℕ) : Fintype.card (GenIndex n) = (n + 1).choose 3 + ∑ r ∈ Finset.Icc 4 n,
  simplePermCount r * (n + 1).choose (r + 1) :=
  let Sp (r) : Finset (Perm (Fin r)) := {σ | IsSimplePerm σ ∧ σ ≠ 1}
  have e : yX n ≃ Σ r : Fin (n + 1), (univ : Finset (Fin (n + 1))).powersetCard (r.1 + 1) ×
      Sp r.1 := ⟨fun g => ⟨⟨g.arity, fk g⟩, ⟨univ.image g.cut, mem_powersetCard.2
        ⟨subset_univ _, by simp [card_image_of_injective _ g.cut_strictMono.injective]⟩⟩,
      ⟨g.quot, ee ⟨g.quot_simple, g.quot_ne_one⟩⟩⟩, fun ⟨r, c, q⟩ =>
      let f := c.1.orderEmbOfFin (mem_powersetCard.1 c.2).2
      ⟨r.1, f, f.strictMono, q.1, (fp q.2).1, (fp q.2).2⟩, fun g => cP rfl
      (CF (aZ _ g.cut_strictMono rfl)) fun _ => rfl, fun _ =>
      Sigma.ext rfl <| heq_of_eq <| PX (SX <| coe_injective <| by simp) rfl⟩
  (by
  simp only [Fintype.card_congr e, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
    card_powersetCard, card_univ, FF, mul_comm ((n + 1).choose _),
    Fin.sum_univ_eq_sum_range fun r => (Sp r).card * (n + 1).choose (r + 1)]
  have a {r} (h : r < 2 ∨ r = 3) : (Sp r).card = 0 := card_eq_zero.2 <| filter_eq_empty_iff.2
    fun σ _ p => h.elim p.1.1.not_gt fun e => by cases e; exact bC σ p.1
  have b : (Sp 2).card = 1 := by
    rw [show Sp 2 = univ.erase 1 by ext; simp [Sp, dC]]; simp [Fintype.card_perm]
  rcases lt_or_ge n 2 with _ | _
  · rw [Nat.choose_eq_zero_of_lt (by omega), Icc_eq_empty (by omega), sum_empty, zero_add]
    exact SZ fun r l => by rw [a (by rw [mem_range] at l; omega), M1]
  rw [← add_sum_erase _ _ (mem_range.2 (by omega : 2 < n + 1)), b, M3, ← sum_subset
    (s₁ := Icc 4 n) (fun r h => by rw [mem_Icc] at h; rw [mem_erase, mem_range]; omega)
    fun r h nh => by
      simp only [mem_erase, mem_range, mem_Icc] at h nh; rw [a (by omega), M1]]
  exact congrArg (_ + ·) <| sum_congr rfl fun r h => congrArg (card · * _) <| ext fun _ => by
    simp only [Sp, mem_filter, MU, true_and, and_iff_left_iff_imp]; exact bA (mem_Icc.1 h).1)
end SectionP3
section
open Finset
private def aJ {m n : ℕ} (sc : Fin (m + 1) → Fin (n + 1)) (u : Fin m) (x : ℕ) : Prop :=
  (sc u.castSucc).1 ≤ x ∧ x < (sc u.succ).1
private lemma ah {n : ℕ} {g : yX n} {p : yV n} :
  p ∈ genInvSet g ↔ ∃ u v : Fin g.arity, u < v ∧ g.quot v < g.quot u ∧
    (g.cut u.castSucc).1 ≤ p.1.1.1 ∧ p.1.1.1 < (g.cut u.succ).1 ∧
    (g.cut v.castSucc).1 ≤ p.1.2.1 ∧ p.1.2.1 < (g.cut v.succ).1 := by
  simp only [genInvSet, mem_filter, MU, true_and]
private lemma bb {n : ℕ} {g : yX n} {p : yV n} : p ∈ genInvSet g ↔
  ∃ u v, u < v ∧ g.quot v < g.quot u ∧ aJ g.cut u p.1.1.1 ∧ aJ g.cut v p.1.2.1 :=
  ah.trans (by simp only [aJ, and_assoc])
private lemma dF {m n : ℕ} {sc : Fin (m + 1) → Fin (n + 1)} (h : StrictMono sc)
  {u v : Fin m} (l : u < v) : (sc u.succ).1 ≤ (sc v.castSucc).1 :=
  h.monotone (Nat.succ_le_of_lt l)
private lemma cj {m n : ℕ} {sc : Fin (m + 1) → Fin (n + 1)} (_h : StrictMono sc)
  {x : ℕ} (h0 : (sc 0).1 ≤ x) (hr : x < (sc (last m)).1) : ∃ u : Fin m, aJ sc u x :=
  let S : Finset (Fin (m + 1)) := univ.filter fun k => (sc k).1 ≤ x
  have a : S.Nonempty := ⟨0, z1.mpr ⟨MU _, h0⟩⟩; let k := S.max' a
  have b : (sc k).1 ≤ x := (z1.mp (max'_mem S a)).2
  have c : k.1 < m := not_le.mp fun _ => by
    rw [show k = last m from FX (show k.1 = m by have := k.2; omega)] at b; omega
  ⟨⟨k.1, c⟩, b, not_le.mp fun l => NT
    (le_max' S ⟨k.1 + 1, Nat.succ_lt_succ c⟩ (z1.mpr ⟨MU _, l⟩)) k.1.lt_succ_self⟩
private lemma db {m n : ℕ} {sc : Fin (m + 1) → Fin (n + 1)} (h : StrictMono sc)
  {u v : Fin m} {x y : ℕ} (hx : (sc u.castSucc).1 ≤ x) (hy : y < (sc v.succ).1) (hxy : x ≤ y) :
  u ≤ v := not_lt.mp fun l => by have := dF h l; omega
private lemma aF {m n : ℕ} {sc : Fin (m + 1) → Fin (n + 1)} (h : StrictMono sc)
  {u v : Fin m} {x : ℕ} (hu : aJ sc u x) (hv : aJ sc v x) : u = v :=
  LA (db h hu.1 hv.2 le_rfl) (db h hv.1 hu.2 le_rfl)
private lemma aR {n : ℕ} (g : yX n) {u v : Fin g.arity} (h : u < v) :
  (g.cut u.succ).1 ≤ (g.cut v.castSucc).1 := dF (yC g) h
private lemma aE {n : ℕ} (g : yX n) {x : ℕ}
  (h0 : (g.cut 0).1 ≤ x) (hr : x < (g.cut (last g.arity)).1) :
  ∃ u : Fin g.arity, (g.cut u.castSucc).1 ≤ x ∧ x < (g.cut u.succ).1 :=
  cj (yC g) h0 hr
private lemma eh {n : ℕ} (g : yX n) {u v : Fin g.arity} {x y : ℕ}
  (hx1 : (g.cut u.castSucc).1 ≤ x) (_hx2 : x < (g.cut u.succ).1)
  (_hy1 : (g.cut v.castSucc).1 ≤ y) (hy2 : y < (g.cut v.succ).1) (hxy : x ≤ y) : u ≤ v :=
  db (yC g) hx1 hy2 hxy
private lemma aU {n : ℕ} (g : yX n) {u v : Fin g.arity} {x : ℕ}
  (hu1 : (g.cut u.castSucc).1 ≤ x) (hu2 : x < (g.cut u.succ).1)
  (hv1 : (g.cut v.castSucc).1 ≤ x) (hv2 : x < (g.cut v.succ).1) : u = v :=
  aF (yC g) ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
private lemma c8 {n : ℕ} (g : yX n) (k : Fin (g.arity + 1)) :
  (g.cut 0).1 ≤ (g.cut k).1 ∧ (g.cut k).1 ≤ (g.cut (last g.arity)).1 :=
  ⟨(yC g).monotone (Fin.zero_le k), (yC g).monotone (Fin.le_last k)⟩
private def bH {n : ℕ} (g : yX n) (u : Fin g.arity) : Fin n :=
  ⟨(g.cut u.castSucc).1, lt_of_lt_of_le (yC g Fin.castSucc_lt_succ)
    (Nat.le_of_lt_succ (g.cut u.succ).2)⟩
private lemma af {n : ℕ} (g : yX n) (u : Fin g.arity) :
  aJ g.cut u (bH g u).1 := ⟨le_rfl, yC g Fin.castSucc_lt_succ⟩
private lemma cU {n : ℕ} (g : yX n) {u v : Fin g.arity} (h : u < v) :
  bH g u < bH g v := (af g u).2.trans_le (aR g h)
private lemma dG {n : ℕ} (g : yX n) {u v : Fin g.arity} (h : u < v) :
  mkPosPair (bH g u) (bH g v) (cU g h) ∈ genInvSet g ↔ g.quot v < g.quot u :=
  ⟨fun m => let ⟨_, _, _, q, a, b⟩ := bb.mp m
    aF (yC g) (af g u) a ▸ aF (yC g) (af g v) b ▸ q,
   fun q => bb.mpr ⟨u, v, h, q, af g u, af g v⟩⟩
private lemma gj {n : ℕ} (g : yX n) (u : Fin g.arity) :
  ∃ y : Fin n, y.1 + 1 = (g.cut u.succ).1 ∧ aJ g.cut u y.1 :=
  have : (g.cut u.castSucc).1 < (g.cut u.succ).1 := yC g Fin.castSucc_lt_succ
  have := (g.cut u.succ).2
  ⟨⟨(g.cut u.succ).1 - 1, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
private lemma bZ {n : ℕ} {g : yX n} {p : yV n} (hp : p ∈ genInvSet g) :
  (g.cut 0).1 ≤ p.1.1.1 ∧ p.1.2.1 < (g.cut (last g.arity)).1 :=
  let ⟨u, v, _, _, c, d⟩ := bb.mp hp
  ⟨(c8 g u.castSucc).1.trans c.1, d.2.trans_le (c8 g v.succ).2⟩
private lemma aK {n : ℕ} (g : yX n) : g.arity = 2 ∨ 4 ≤ g.arity := by
  have := g.quot_simple.1; by_cases a : g.arity = 3
  · cases g; dsimp only at a; subst a; exact absurd ‹_› (bC _)
  · omega
private lemma eG {n : ℕ} (g : yX n) (h2 : g.arity = 2) :
  g.quot (⟨1, by omega⟩ : Fin g.arity) < g.quot ⟨0, by omega⟩ := by
  by_contra h; refine g.quot_ne_one (EX fun i => FX ?_)
  have : (g.quot ⟨0, by omega⟩).1 < (g.quot ⟨1, by omega⟩).1 :=
    lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne (g.quot.injective.ne (by simp)))
  have := (g.quot ⟨1, by omega⟩).2
  rcases (show i.1 = 0 ∨ i.1 = 1 by have := i.2; omega) with e | e <;>
    [rw [show i = ⟨0, by omega⟩ from Fin.ext e]; rw [show i = ⟨1, by omega⟩ from Fin.ext e]] <;>
    [change _ = 0; change _ = 1] <;> omega
lemma am {n : ℕ} (g : GenIndex n) : IsPairBiconvex (genInvSet g) :=
  ⟨fun _ _ _ _ _ h1 h2 => by
    obtain ⟨u, v, a, q1, hi, hj⟩ := bb.mp h1; obtain ⟨_, w, b, q2, hj', hk⟩ := bb.mp h2
    cases aF g.cut_strictMono hj hj'; exact bb.mpr ⟨u, w, a.trans b, q2.trans q1, hi, hk⟩,
   fun _ _ _ l1 l2 h => by
    obtain ⟨u, w, a, q, hi, hk⟩ := bb.mp h
    obtain ⟨v, hj⟩ := aE g ((c8 g u.castSucc).1.trans (hi.1.trans l1.le))
      (lt_of_lt_of_le (lt_trans l2 hk.2) (c8 g w.succ).2)
    rcases eq_or_lt_of_le (db g.cut_strictMono hi.1 hj.2 l1.le) with rfl | b
    · exact inr (bb.mpr ⟨u, w, a, q, hj, hk⟩)
    · rcases eq_or_lt_of_le (db g.cut_strictMono hj.1 hk.2 l2.le) with rfl | c
      · exact inl (bb.mpr ⟨u, v, b, q, hi, hj⟩)
      · exact (lt_or_ge (g.quot v) (g.quot u)).imp (fun r => bb.mpr ⟨u, v, b, r, hi, hj⟩)
          fun r => bb.mpr ⟨v, w, c, q.trans_le r, hj, hk⟩⟩
noncomputable def genPerm {n : ℕ} (g : GenIndex n) : Perm (Fin n) :=
  ((isPairBiconvex_iff_existsUnique_permInvSet (genInvSet g)).mp (am g)).choose
private lemma a4 {n : ℕ} (g : yX n) : permInvSet (genPerm g) = genInvSet g :=
  ((zP (genInvSet g)).mp
    (am g)).choose_spec.1
private lemma gY {r : ℕ} (σ : Perm (Fin r)) (u : Fin r)
  (b : ∀ v < u, σ v < σ u) (hr : ∀ v, u < v → σ u < σ v) : σ u = u := by
  have a : (Iio u).image σ = Iio (σ u) := ext fun w => by
    simp only [mem_image, mem_Iio]
    exact ⟨fun ⟨v, l, e⟩ => e ▸ b v l, fun l => ⟨σ.symm w, not_le.mp fun h =>
      (eq_or_lt_of_le h).elim (fun e => l.ne (by simpa using congrArg σ e.symm))
        fun g => lt_asymm l (by simpa using hr _ g), by simp⟩⟩
  simpa [card_image_of_injective _ σ.injective, Fin.ext_iff] using (congrArg card a).symm
private def bB {r : ℕ} (σ : Perm (Fin r)) (u v : Fin r) : Prop :=
  (u < v ∧ σ v < σ u) ∨ (v < u ∧ σ u < σ v)
private def bk {n : ℕ} (S : Finset (yV n)) (x y : Fin n) : Prop :=
  (∃ h : x < y, mkPosPair x y h ∈ S) ∨ (∃ h : y < x, mkPosPair y x h ∈ S)
private lemma cK {r : ℕ} {σ : Perm (Fin r)} {u : Fin r} : ¬ bB σ u u :=
  fun h => h.elim (fun k => k.1.false) fun k => k.1.false
private lemma e7 {n : ℕ} {S T : Finset (yV n)} (h : S ⊆ T) {x y : Fin n} :
  bk S x y → bk T x y := Or.imp (fun ⟨l, m⟩ => ⟨l, h m⟩) fun ⟨l, m⟩ => ⟨l, h m⟩
private lemma bJ {n : ℕ} (g : yX n) {x y : Fin n} {u v : Fin g.arity}
  (hx : aJ g.cut u x.1) (hy : aJ g.cut v y.1) :
  bk (genInvSet g) x y ↔ bB g.quot u v :=
  ⟨Or.imp (fun ⟨_, m⟩ => let ⟨_, _, l, q, a, b⟩ := bb.mp m
      aF (yC g) hx a ▸ aF (yC g) hy b ▸ ⟨l, q⟩)
    fun ⟨_, m⟩ => let ⟨_, _, l, q, b, a⟩ := bb.mp m
      aF (yC g) hx a ▸ aF (yC g) hy b ▸ ⟨l, q⟩,
   Or.imp (fun ⟨l, q⟩ => ⟨hx.2.trans_le ((aR g l).trans hy.1), bb.mpr ⟨u, v, l, q, hx, hy⟩⟩)
    fun ⟨l, q⟩ => ⟨hy.2.trans_le ((aR g l).trans hx.1), bb.mpr ⟨v, u, l, q, hy, hx⟩⟩⟩
private lemma bK {r : ℕ} {σ : Perm (Fin r)} (hs : yK σ)
  (d : σ ≠ 1) (u : Fin r) : ∃ v : Fin r, bB σ u v := by
  by_contra h
  have gt : ∀ v < u, σ v < σ u := fun v l =>
    lt_of_le_of_ne (not_lt.mp fun q => h ⟨v, inr ⟨l, q⟩⟩) (σ.injective.ne l.ne)
  have lt : ∀ v, u < v → σ u < σ v := fun v l =>
    lt_of_le_of_ne (not_lt.mp fun q => h ⟨v, inl ⟨l, q⟩⟩) (σ.injective.ne l.ne)
  have a := gY σ u gt lt
  have b : ∀ x : Fin r, (x.1 < u.1 ↔ (σ x).1 < u.1) ∧ (u.1 < x.1 ↔ u.1 < (σ x).1) := fun x => by
    rcases lt_trichotomy x u with l | rfl | l
    · have : (σ x).1 < u.1 := a ▸ gt x l; change x.1 < u.1 at l; omega
    · simp [a]
    · have : u.1 < (σ x).1 := a ▸ lt x l; change u.1 < x.1 at l; omega
  rcases zL hs.1 with _ | _
  · exact d (EX fun x => FX (by have := b x; change (σ x).1 = x.1; omega))
  · by_cases c : u.1 = 0
    · exact absurd (hs.2 1 r (by omega) le_rfl ⟨1, fun x => by have := (b x).2; omega⟩) (by omega)
    · let m := if u.1 + 1 < r then u.1 + 1 else u.1
      have : 0 < m ∧ m ≤ r ∧ m ≠ 1 ∧ m ≠ r := by dsimp only [m]; split_ifs <;> omega
      exact absurd (hs.2 0 m this.1 this.2.1
        ⟨0, fun x => by dsimp only [m]; have := b x; split_ifs <;> omega⟩) (by omega)
private lemma gZ {n : ℕ} (g : yX n) : ∃ (u : Fin g.arity) (y : Fin n),
  y.1 + 1 = (g.cut (last g.arity)).1 ∧ aJ g.cut u y.1 := by
  have := g.quot_simple.1; let u : Fin g.arity := ⟨g.arity - 1, by omega⟩
  obtain ⟨y, ey, a⟩ := gj g u; exact ⟨u, y, (show u.succ = last g.arity from
    FX (show g.arity - 1 + 1 = g.arity by omega)) ▸ ey, a⟩
private lemma eH {n : ℕ} (g : yX n) : (∃ p ∈ genInvSet g, p.1.1.1 = (g.cut 0).1) ∧
  ∃ p ∈ genInvSet g, p.1.2.1 + 1 = (g.cut (last g.arity)).1 := by
  have := g.quot_simple.1; refine ⟨?_, ?_⟩
  · obtain ⟨_, ⟨l, q⟩ | ⟨l, _⟩⟩ := bK g.quot_simple g.quot_ne_one ⟨0, by omega⟩
    · exact ⟨_, (dG g l).mpr q, rfl⟩
    · exact absurd l (Nat.not_lt_zero _)
  · obtain ⟨u, y, ey, a⟩ := gZ g
    obtain ⟨t, ⟨l, _⟩ | ⟨l, q⟩⟩ := bK g.quot_simple g.quot_ne_one u
    · exact absurd (aR g l) (by
        have := (c8 g t.succ).2; have := (af g t).2; have := a.2; dsimp only [bH] at *; omega)
    · exact ⟨mkPosPair _ y ((af g t).2.trans_le ((aR g l).trans a.1)),
        ah.mpr ⟨t, u, l, q, le_rfl, (af g t).2, a.1, a.2⟩, ey⟩
private lemma aD {n : ℕ} (g : yX n) : (genInvSet g).Nonempty :=
  let ⟨p, m, _⟩ := (eH g).1; ⟨p, m⟩
private lemma cA (n : ℕ) : Injective (@genInvSet n) := by
  classical
  intro g h j; let d (f : yX n) (x y : Fin n) := ∃ u, aJ f.cut u x.1 ∧ aJ f.cut u y.1
  have s : ∀ (f : yX n) a, (∃ z, bk (genInvSet f) a z) ↔ d f a a := fun f a =>
    ⟨fun ⟨_, e⟩ => e.elim
      (fun ⟨_, m⟩ => let ⟨u, _, _, _, r⟩ := ah.mp m; ⟨u, ⟨r.1, r.2.1⟩, r.1, r.2.1⟩)
      fun ⟨_, m⟩ => let ⟨_, u, _, _, _, _, r⟩ := ah.mp m; ⟨u, r, r⟩,
     fun ⟨u, ha, _⟩ => let ⟨v, e⟩ := bK f.quot_simple f.quot_ne_one u
      ⟨bH f v, (bJ f ha (af f v)).mpr e⟩⟩
  have ch : ∀ (f : yX n) x y, d f x y ↔ (∃ z, bk (genInvSet f) x z) ∧
      ∀ z, bk (genInvSet f) x z ↔ bk (genInvSet f) y z := fun f x y => by
    refine ⟨fun ⟨u, q, hy⟩ => ⟨(s f x).mpr ⟨u, q, q⟩, fun z =>
      if h : d f z z then let ⟨v, hv, _⟩ := h; (bJ f q hv).trans (bJ f hy hv).symm
      else ⟨fun e => (h ((s f z).mp ⟨x, e.symm⟩)).elim,
        fun e => (h ((s f z).mp ⟨y, e.symm⟩)).elim⟩⟩, fun ⟨⟨z, hz⟩, hi⟩ => ?_⟩
    obtain ⟨u, q, _⟩ := (s f x).mp ⟨z, hz⟩; obtain ⟨v, hy, _⟩ := (s f y).mp ⟨z, (hi z).mp hz⟩
    rcases eq_or_ne u v with rfl | ne; · exact ⟨u, q, hy⟩
    have tw : ∀ w, bB f.quot w u ↔ bB f.quot w v := fun w => (bJ f (af f w) q).symm.trans
        (Or.comm.trans ((hi _).trans (Or.comm.trans (bJ f (af f w) hy))))
    exfalso; rcases aK f with _ | f4
    · obtain ⟨w, hw⟩ := bK f.quot_simple f.quot_ne_one u
      have := Fin.val_ne_of_ne (fun e => cK (e ▸ hw) : w ≠ u); have := Fin.val_ne_of_ne ne
      exact cK ((tw v).mp ((show w = v from FX (by omega)) ▸ hw.symm))
    · refine aQ f4 f.quot_simple {u, v} (by rw [card_pair ne])
        (by rw [card_pair ne]; omega) fun w _ => ?_
      have eq : ∀ t ∈ ({u, v} : Finset _), bB f.quot w t ↔ bB f.quot w u := fun t m =>
        (z5.mp m).elim (· ▸ Iff.rfl) fun m => z6.mp m ▸ (tw w).symm
      exact (em _).imp (fun r t m => (eq t m).mpr r) fun r t m => mt (eq t m).mp r
  have ct : ∀ (f : yX n) (c : Fin (n + 1)), (∃ k, f.cut k = c) ↔
      (∃ x : Fin n, x.1 + 1 = c.1 ∧ d f x x ∧ ∀ y : Fin n, y.1 = c.1 → ¬ d f x y) ∨
      ∃ y : Fin n, y.1 = c.1 ∧ d f y y ∧ ∀ x : Fin n, x.1 + 1 = c.1 → ¬ d f x y := fun f c => by
    have := f.quot_simple.1; refine ⟨fun ⟨k, hk⟩ => ?_, fun jc => ?_⟩
    · subst hk; rcases eq_or_ne k 0 with rfl | k0
      · exact inr ⟨bH f ⟨0, by omega⟩, rfl, ⟨_, af f _, af f _⟩,
          fun _ _ ⟨v, h, _⟩ => by have := (c8 f v.castSucc).1; have := h.1; omega⟩
      · have : 0 < k.1 := Nat.pos_of_ne_zero fun e => k0 (FX e)
        have us : (⟨k.1 - 1, by omega⟩ : Fin f.arity).succ = k := FX (show _ + 1 = _ by omega)
        obtain ⟨x, ex, hu⟩ := gj f ⟨k.1 - 1, by omega⟩
        exact inl ⟨x, us ▸ ex, ⟨_, hu, hu⟩, fun _ _ ⟨_, a, b⟩ => by
          have := b.2; rw [aF f.cut_strictMono a hu, us] at this; omega⟩
    · rcases jc with ⟨_, _, ⟨u, h, _⟩, no⟩ | ⟨_, _, ⟨u, h, _⟩, no⟩
      · refine ⟨u.succ, FX (by_contra fun _ : (f.cut u.succ).1 ≠ c.1 => ?_)⟩
        have := (f.cut u.succ).2; have := h.1; have := h.2
        exact no ⟨c.1, by omega⟩ rfl ⟨u, h, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨u.castSucc, FX (by_contra fun _ : (f.cut u.castSucc).1 ≠ c.1 =>
          have := h.1; have := h.2; no ⟨c.1 - 1, by omega⟩ (by dsimp only; omega)
            ⟨u, ⟨by dsimp only; omega, by dsimp only; omega⟩, h⟩)⟩
  have hs : ∀ x y, d g x y ↔ d h x y := fun x y => by rw [ch g, ch h, j]
  have hi : univ.image g.cut = univ.image h.cut := ext fun c => by simp [ct, hs]
  have ha : g.arity = h.arity := by
    have := congrArg card hi; simp only [CI _ g.cut_strictMono.injective,
      CI _ h.cut_strictMono.injective, card_fin] at this; omega
  clear d s ch ct hs; rcases g with ⟨r, cg, mg, qg, sg, ng⟩; rcases h with ⟨_, ch', mh, qh, sh, nh⟩
  dsimp only at ha hi j; subst ha; obtain rfl : cg = ch' := (mg.range_inj mh).mp
    (by simpa only [coe_image, coe_univ, Set.image_univ] using congrArg SetLike.coe hi)
  cases Subsingleton.elim mg mh; cases ak r <| ext fun p => a9.trans
    ((dG ⟨r, cg, mg, qg, sg, ng⟩ p.2).symm.trans ((Finset.ext_iff.mp j _).trans
      ((dG ⟨r, cg, mg, qh, sh, nh⟩ p.2).trans a9.symm)))
  rfl
def IsIndecompPerm {n : ℕ} (π : Perm (Fin n)) : Prop :=
  π ≠ 1 ∧ ∀ u v : Perm (Fin n), Disjoint (permInvSet u) (permInvSet v) →
    permInvSet u ∪ permInvSet v = permInvSet π → u = 1 ∨ v = 1
private lemma eJ {n : ℕ} {A B : Finset (yV n)} (hA : zK A)
  (hB : zK B) (hdj : Disjoint A B) {p q : yV n} (hp : p ∈ A ∪ B)
  (hf : ∀ C, zK C → C ⊆ A ∪ B → p ∈ C → q ∈ C) : p ∈ A ↔ q ∈ A :=
  ⟨hf A hA subset_union_left, fun hq => (mem_union.mp hp).resolve_right fun bp =>
    disjoint_left.mp hdj hq (hf B hB subset_union_right bp)⟩
private lemma fE {n : ℕ} (g : yX n) (jc : 4 ≤ g.arity) (w : Fin g.arity → Fin n)
  (hr : ∀ u, aJ g.cut u (w u).1) {A B : Finset (yV n)} (hA : zK A)
  (hB : zK B) (z : Disjoint A B)
  (hc : ∀ {u v}, u < v → ∀ l, (g.quot v < g.quot u → mkPosPair (w u) (w v) l ∈ A ∪ B) ∧
    (g.quot u < g.quot v → mkPosPair (w u) (w v) l ∉ A ∪ B))
  {u₁ v₁ u₂ v₂ : Fin g.arity} (h1 : u₁ < v₁) (h2 : u₂ < v₂)
  (q1 : g.quot v₁ < g.quot u₁) (q2 : g.quot v₂ < g.quot u₂)
  (l1 : w u₁ < w v₁) (l2 : w u₂ < w v₂)
  (m1 : mkPosPair (w u₁) (w v₁) l1 ∈ A) : mkPosPair (w u₂) (w v₂) l2 ∈ A :=
  have c : ∀ {x y}, x < y → w x < w y := fun h => (hr _).2.trans_le ((aR g h).trans (hr _).1)
  let P x y := bB g.quot x y ∧ bk A (w x) (w y)
  have j : ∀ u v, P u v ↔ P v u := fun _ _ => and_congr Or.comm Or.comm
  have f : ∀ {x y} (h : x < y), g.quot y < g.quot x →
      (P x y ↔ mkPosPair (w x) (w y) (c h) ∈ A) := fun h q =>
    ⟨fun ⟨_, e⟩ => e.elim (fun ⟨_, m⟩ => m) fun ⟨l, _⟩ => absurd l (c h).not_gt,
      fun m => ⟨inl ⟨h, q⟩, inl ⟨c h, m⟩⟩⟩
  have d : ∀ {s t}, s < t → bB g.quot s t → g.quot t < g.quot s :=
    fun l e => e.elim And.right fun k => absurd k.1 l.not_gt
  have r : ∀ a {x y}, x < y → bB g.quot a x → bB g.quot a y →
      ¬ bB g.quot x y → (P a x ↔ P a y) := fun a {x y} l ex ey nxy => by
    have q : g.quot x < g.quot y :=
      lt_of_le_of_ne (not_lt.mp fun k => nxy (inl ⟨l, k⟩)) (g.quot.injective.ne l.ne)
    have no := (hc l (c l)).2 q; rcases lt_trichotomy a x with ax | rfl | xa
    · rw [f ax (d ax ex), f (ax.trans l) (d (ax.trans l) ey)]
      exact (eJ hA hB z ((hc (ax.trans l) _).1 (d (ax.trans l) ey)) fun C p cs m =>
        (p.2 _ _ _ (c ax) (c l) m).resolve_right fun k => no (cs k)).symm
    · exact absurd ex cK
    · rcases lt_trichotomy a y with ay | rfl | ya
      · exact absurd ((d ay ey).trans (d xa ex.symm)) q.not_gt
      · exact absurd ey cK
      · rw [j a x, j a y, f (l.trans ya) (d (l.trans ya) ex.symm), f ya (d ya ey.symm)]
        exact eJ hA hB z ((hc (l.trans ya) _).1 (d (l.trans ya) ex.symm)) fun C p cs m =>
          (p.2 _ _ _ (c l) (c ya) m).resolve_left fun k => no (cs k)
  (by
  by_contra m2
  exact ds (bB g.quot) P (fun _ _ => Or.symm) (fun _ => cK)
    (fun _ _ => (j _ _).mp) (fun _ _ h => h.1)
    (fun M a b => aQ jc g.quot_simple M a (by rwa [FF] at b))
    (fun a x y ne ex ey n => (LG ne).elim (r a · ex ey n)
      fun h => (r a h ey ex (mt Or.symm n)).symm)
    ⟨u₁, v₁, (f h1 q1).mpr m1⟩ ⟨u₂, v₂, inl ⟨h2, q2⟩, fun h => m2 ((f h2 q2).mp h)⟩)
private lemma bV {n : ℕ} (g : yX n) {u : Fin g.arity} (p : yV n)
  (h1 : (g.cut u.castSucc).1 ≤ p.1.1.1) (h2 : p.1.2.1 < (g.cut u.succ).1) :
  p ∉ genInvSet g := fun m => by
  obtain ⟨_, _, l, _, a1, a2, b1, b2⟩ := ah.mp m
  exact l.ne ((aU g a1 a2 h1 (lt_trans p.2 h2)).trans
    (aU g (h1.trans p.2.le) h2 b1 b2))
private lemma dm {n : ℕ} (g : yX n) {A B : Finset (yV n)}
  (x : zK A) (y : zK B) (w : Disjoint A B)
  (t : A ∪ B = genInvSet g) : A = ∅ ∨ B = ∅ :=
  have c : ∀ {p : yV n} {u v} (l : u < v), g.quot v < g.quot u →
      aJ g.cut u p.1.1.1 → aJ g.cut v p.1.2.1 →
      (p ∈ A ↔ mkPosPair (bH g u) (bH g v) (cU g l) ∈ A) :=
    fun {p u v} l q hu hv => by
      have d : bH g u < p.1.2 := (af g u).2.trans_le ((aR g l).trans hv.1)
      have f : mkPosPair (bH g u) p.1.2 d ∈ A ∪ B := t.symm ▸
        ah.mpr ⟨u, v, l, q, le_rfl, (af g u).2, hv.1, hv.2⟩
      have r : mkPosPair (bH g u) p.1.2 d ∈ A ↔ p ∈ A := by
        rcases zL hu.1 with e | lt
        · exact iff_of_eq (congrArg (· ∈ A) (SX (PX (FX e) rfl)))
        · exact eJ x y w f fun C b cs m => (b.2 _ p.1.1 p.1.2 lt p.2 m).resolve_left
            fun k => bV g _ le_rfl hu.2 (t ▸ cs k)
      refine r.symm.trans ?_; rcases zL hv.1 with e | lt
      · exact iff_of_eq (congrArg (· ∈ A) (SX (PX rfl (FX e.symm))))
      · exact eJ x y w f fun C b cs m => (b.2 _ _ _ (cU g l) lt m).resolve_right
          fun k => bV g (mkPosPair (bH g v) p.1.2 lt) le_rfl hv.2 (t ▸ cs k)
  (by
  rcases eq_empty_or_nonempty A with rfl | ⟨p₀, a₀⟩; · exact inl rfl
  refine inr (eq_empty_iff_forall_notMem.mpr fun p a => ?_)
  obtain ⟨u₀, v₀, l₀, q₀, a0, b0⟩ := bb.mp (t ▸ zH B a₀)
  obtain ⟨u, v, l, q, c0, d0⟩ := bb.mp (t ▸ zE A a); have j := (c l₀ q₀ a0 b0).mp a₀
  exact DL.mp w ((c l q c0 d0).mpr <| (aK g).elim
    (fun _ => (show u = u₀ from FX (by omega)) ▸ (show v = v₀ from FX (by omega)) ▸ j)
    fun s => fE g s _ (af g) x y w
      (fun h _ => by rw [t, dG g h]; exact ⟨id, lt_asymm⟩) l₀ l q₀ q _ _ j) a)
private def dU {n : ℕ} (π : Perm (Fin n)) (a b : ℕ) : Prop :=
  ∀ x : Fin n, (a ≤ x.1 ∧ x.1 < b) ↔ (a ≤ (π x).1 ∧ (π x).1 < b)
private def fF {n : ℕ} (π : Perm (Fin n)) (a s b : ℕ) : Prop :=
  a < s ∧ s < b ∧ ∀ x : Fin n, (a ≤ x.1 ∧ x.1 < s) ↔ (a + b - s ≤ (π x).1 ∧ (π x).1 < b)
private lemma gB {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
  IsIntervalPerm π x.1 (x.1 + 1) := ⟨(π x).1, fun y => by
  rw [Nat.add_sub_cancel_left, show x.1 ≤ y.1 ∧ y.1 < x.1 + 1 ↔ y = x by rw [Fin.ext_iff]; omega,
    show (π x).1 ≤ (π y).1 ∧ (π y).1 < (π x).1 + 1 ↔ y = x by
      rw [← π.injective.eq_iff, Fin.ext_iff]; omega]⟩
private lemma dA {n : ℕ} (π : Perm (Fin n)) {a b c d : ℕ} (hb : b ≤ n)
  (h : ∀ x : Fin n, a ≤ x.1 → x.1 < b → c ≤ (π x).1 ∧ (π x).1 < d) : b - a ≤ d - c :=
  let f k := if hk : k < n then (π ⟨k, hk⟩).1 else 0
  have g : Set.InjOn f (Ico a b) := fun x r y w e => by
    have p := (mem_Ico.mp r).2.trans_le hb; have q := (mem_Ico.mp w).2.trans_le hb
    simp only [f, dif_pos p, dif_pos q] at e; exact congrArg Fin.val (π.injective (FX e))
  (by
  simpa only [card_image_of_injOn g, Nat.card_Ico] using CL (s := (Ico a b).image f)
    (t := Ico c d) fun _ z => by
      obtain ⟨k, hk, rfl⟩ := z3.mp z; obtain ⟨h1, j⟩ := mem_Ico.mp hk
      simp only [f, dif_pos (j.trans_le hb), mem_Ico]; exact h ⟨k, j.trans_le hb⟩ h1 j)
private lemma a7 {n : ℕ} {c₀ c₁ c₂ : Fin (n + 1)} {f : c₀ < c₁} {h12 : c₁ < c₂} {p : yV n} :
  p ∈ genInvSet (blockGen c₀ c₁ c₂ f h12) ↔
    c₀.1 ≤ p.1.1.1 ∧ p.1.1.1 < c₁.1 ∧ c₁.1 ≤ p.1.2.1 ∧ p.1.2.1 < c₂.1 := by
  refine ah.trans ⟨fun ⟨u, v, l, _, a, b, d, e⟩ => ?_, fun h =>
    ⟨⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, Fin.zero_lt_one, Fin.zero_lt_one, h⟩⟩
  have _ : u.1 < v.1 := l; have _ : v.1 < 2 := v.2
  rw [show u = ⟨0, Nat.zero_lt_two⟩ from FX (show u.1 = 0 by omega)] at a b
  rw [show v = ⟨1, Nat.one_lt_two⟩ from FX (show v.1 = 1 by omega)] at d e
  exact ⟨a, b, d, e⟩
private lemma bS {n : ℕ} (g : yX n) (h2 : g.arity = 2) :
  g = blockGen (g.cut 0) (g.cut ⟨1, by omega⟩) (g.cut (last g.arity))
    (yC g (show (0 : Fin (g.arity + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one))
    (yC g (show (⟨1, by omega⟩ : Fin (g.arity + 1)) < last g.arity by
      change 1 < g.arity; omega)) := by
  have q := eG g h2; rcases g with ⟨_, _, _, qt, _, _⟩; dsimp only at h2 q ⊢; subst h2
  refine cP rfl (fun | 0 | 1 | 2 => rfl) fun u => ?_
  have := (qt 0).2; have := (qt 1).2; change (qt 1).1 < (qt 0).1 at q
  match u with | 0 => change (qt 0).1 = 1; omega | 1 => change (qt 1).1 = 0; omega
private lemma fr {n : ℕ} {a₀ a₁ a₂ b₀ b₁ b₂ : Fin (n + 1)} {c : a₀ < a₁} {d : a₁ < a₂}
  {b1 : b₀ < b₁} {b2 : b₁ < b₂} (e0 : a₀ = b₀) (e1 : a₁ = b₁) (e2 : a₂ = b₂) :
  blockGen a₀ a₁ a₂ c d = blockGen b₀ b₁ b₂ b1 b2 := by subst e0 e1 e2; rfl
open scoped Classical in
private lemma gQ {n : ℕ} (π : Perm (Fin n)) {a b : ℕ} (jy : a + 2 ≤ b) (hb : b ≤ n)
  (jv : dU π a b) (jw : ∀ s, a < s → s < b → ¬ dU π a s)
  (jx : ∀ s, ¬ fF π a s b) :
  ∃ g : yX n, 4 ≤ g.arity ∧ (g.cut 0).1 = a ∧ (g.cut (last g.arity)).1 = b ∧
    ∀ p : yV n, a ≤ p.1.1.1 → p.1.2.1 < b →
      (p ∈ permInvSet π ↔ p ∈ genInvSet g ∨ ∃ u : Fin g.arity,
        (g.cut u.castSucc).1 ≤ p.1.1.1 ∧ p.1.2.1 < (g.cut u.succ).1 ∧ p ∈ permInvSet π) :=
  let z x := if x = a then b - 1 else b
  have lb : ∀ x < b, x + 1 ≤ z x ∧ z x ≤ b := fun _ _ => by
    dsimp only [z]; split_ifs <;> omega
  let S x := (Icc (x + 1) (z x)).filter (IsIntervalPerm π x)
  have jq : ∀ x (h : x < b), (S x).Nonempty := fun x h =>
    ⟨x + 1, z1.mpr ⟨mem_Icc.mpr ⟨le_rfl, (lb x h).1⟩, gB π ⟨x, h.trans_le hb⟩⟩⟩
  let j x := if h : x < b then (S x).max' (jq x h) else b
  have je : ∀ x < b, x < j x ∧ j x ≤ z x ∧ IsIntervalPerm π x (j x) ∧
      ∀ d, x < d → d ≤ z x → IsIntervalPerm π x d → d ≤ j x := fun x h => by
    simp only [j, dif_pos h]; obtain ⟨m, hi⟩ := z1.mp (max'_mem _ (jq x h))
    exact ⟨(mem_Icc.mp m).1, (mem_Icc.mp m).2, hi, fun d d1 d2 d3 =>
      le_max' _ d (z1.mpr ⟨mem_Icc.mpr ⟨d1, d2⟩, d3⟩)⟩
  let seq : ℕ → ℕ := Nat.rec a fun _ => j
  have jc : ∀ k, min b (a + k) ≤ seq k ∧ seq k ≤ b := fun k => by
    induction k with
    | zero => exact ⟨min_le_right _ _, show a ≤ b by omega⟩
    | succ k ih =>
      change _ ≤ j (seq k) ∧ j (seq k) ≤ b
      exact if h : seq k < b then by have := je _ h; have := (lb _ h).2; omega
      else by simp only [j, dif_neg h]; exact ⟨min_le_left _ _, le_rfl⟩
  let d := Classical.decPred fun k => seq k = b
  have jn : ∃ k, seq k = b := ⟨b - a, by have := jc (b - a); omega⟩
  let r := @Nat.find _ d jn; have jf : seq r = b := @Nat.find_spec _ d jn
  have jg : ∀ k < r, seq k < b := fun k l => lt_of_le_of_ne (jc k).2 (@Nat.find_min _ d jn _ l)
  let cut (k : Fin (r + 1)) : Fin (n + 1) := ⟨seq k.1, by have := (jc k.1).2; omega⟩
  have cm : StrictMono cut := Fin.strictMono_iff_lt_succ.mpr fun k => (je _ (jg k.1 k.2)).1
  have r2 : 2 ≤ r := by_contra fun _ => by
    rcases (show r = 0 ∨ r = 1 by omega) with e | e <;> rw [e] at jf
    · change a = b at jf; omega
    · have := (je a (by omega)).2.1; simp only [z, if_true] at this
      change j a = b at jf; omega
  have js : ∀ u : Fin r, IsIntervalPerm π (seq u.1) (seq (u.1 + 1)) :=
    fun u => (je _ (jg u.1 u.2)).2.2.1
  (Classical.axiomOfChoice js).elim fun im him =>
  let ln (u : Fin r) := seq (u.1 + 1) - seq u.1
  have lp : ∀ u, 0 < ln u := fun u => Nat.sub_pos_of_lt (cm (Fin.castSucc_lt_succ (i := u)))
  have bd : ∀ u, a ≤ im u ∧ im u + ln u ≤ b := fun u => by
    have h1 := lp u; have := jc u.1; have := jc (u.1 + 1); dsimp only [ln] at h1 ⊢
    have := dA π (by omega) fun x x1 x2 => ⟨((him u x).mp ⟨x1, x2⟩).1, (π x).2⟩
    have f : ∀ y, im u ≤ y → y < im u + (seq (u.1 + 1) - seq u.1) → a ≤ y ∧ y < b :=
      fun y y1 y2 => by
        have := (him u (π.symm ⟨y, by omega⟩)).mpr (by simpa using ⟨y1, y2⟩)
        simpa using (jv (π.symm ⟨y, by omega⟩)).mp ⟨by omega, by omega⟩
    exact ⟨(f _ le_rfl (by omega)).1,
      by have := (f (im u + (seq (u.1 + 1) - seq u.1) - 1) (by omega) (by omega)).2; omega⟩
  have dj : ∀ u v, u ≠ v → im u + ln u ≤ im v ∨ im v + ln v ≤ im u := fun u v ne =>
    by_contra fun _ => by
      have := lp u; have := lp v
      let x := π.symm ⟨max (im u) (im v), by have := (bd u).2; have := (bd v).2; omega⟩
      have m : ∀ w, im w ≤ max (im u) (im v) → max (im u) (im v) < im w + ln w → aJ cut w x.1 :=
        fun w l1 l2 => (him w x).mpr (by simp only [x, π.apply_symm_apply]; exact ⟨l1, l2⟩)
      exact ne (aF cm (m u (le_max_left _ _) (by omega)) (m v (le_max_right _ _) (by omega)))
  have inj : Injective im := fun u v _ => by_contra fun ne => by
    have := lp u; have := lp v; rcases dj u v ne with h | h <;> omega
  have jt : r ≠ 2 := fun e => by
    let u0 : Fin r := ⟨0, by omega⟩; let u1 : Fin r := ⟨1, by omega⟩
    have s0 : seq 0 = a := rfl; have s2 : seq 2 = b := e ▸ jf; have s1 : a < seq 1 ∧ seq 1 < b :=
      ⟨by have := lp u0; simp only [ln, u0, zero_add, s0] at this; omega, jg 1 (by omega)⟩
    have v0 : u0.1 = 0 := rfl; have v1 : u1.1 = 1 := rfl
    have b0 := bd u0; have b1 := bd u1; simp only [ln, v0, v1, zero_add, s0, s2] at b0 b1
    have h0 : ∀ x, a ≤ x.1 ∧ x.1 < seq 1 ↔ im u0 ≤ (π x).1 ∧ (π x).1 < im u0 + (seq 1 - a) :=
      fun x => by simpa only [v0, zero_add, s0] using him u0 x
    rcases dj u0 u1 (by simp [u0, u1]) with h | h <;> simp only [ln, v0, v1, zero_add, s0, s2] at h
    · exact jw _ s1.1 s1.2 fun x => by
        have := h0 x; rwa [show im u0 = a by omega, show a + (seq 1 - a) = seq 1 by omega] at this
    · exact jx _ ⟨s1.1, s1.2, fun x => by
        have := h0 x; rwa [show im u0 = a + b - seq 1 by omega,
          show a + b - seq 1 + (seq 1 - a) = b by omega] at this⟩
  let eI : Fin r ≃ (univ.image im) := ofBijective
    (fun u => ⟨im u, z7 _ (MU u)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => inj (Subtype.mk.inj e), by simp [card_image_of_injective _ inj]⟩)
  let oi := (univ.image im).orderIsoOfFin (by rw [CI _ inj, card_fin])
  let σ : Perm (Fin r) := eI.trans oi.symm.toEquiv
  have jj : ∀ u v, σ u < σ v ↔ im u < im v := fun _ _ => oi.symm.lt_iff_lt
  have jd : yK σ := by
    refine ⟨r2, fun u v jr ju ⟨c, hc⟩ => ?_⟩
    let fu : Fin (r + 1) := ⟨u, by omega⟩; let fv : Fin (r + 1) := ⟨v, by omega⟩
    let U : Finset (Fin r) := univ.filter fun w => u ≤ w.1 ∧ w.1 < v
    have ne : U.Nonempty := ⟨⟨u, by omega⟩, z1.mpr ⟨MU _, le_rfl, jr⟩⟩
    let jh w := im w + ln w
    set lo := (U.image im).min' (ne.image im); set hi := (U.image jh).max' (ne.image jh)
    obtain ⟨w₁, m1, jp⟩ := z3.mp (min'_mem (U.image im) (ne.image im))
    obtain ⟨w₂, m2, jm⟩ := z3.mp (max'_mem (U.image jh) (ne.image jh))
    change im w₁ = lo at jp; change im w₂ + ln w₂ = hi at jm
    have ct : ∀ x : Fin n, seq u ≤ x.1 ∧ x.1 < seq v ↔ lo ≤ (π x).1 ∧ (π x).1 < hi := fun x => by
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨w, w1, w2⟩ := cj cm ((Fin.le_def.mp (cm.monotone fu.zero_le)).trans hx.1)
          (hx.2.trans_le (cm.monotone fv.le_last))
        have wU : w ∈ U := z1.mpr ⟨MU _,
          not_lt.mp fun l => NT (Fin.le_def.mp (cm.monotone (show w.succ ≤ fu from l)))
            (hx.1.trans_lt w2),
          not_le.mp fun l => NT (Fin.le_def.mp (cm.monotone (show fv ≤ w.castSucc from
            l))) (w1.trans_lt hx.2)⟩
        have p := (him w x).mp ⟨w1, w2⟩; exact ⟨(min'_le _ _ (z7 _ wU)).trans p.1,
          p.2.trans_le (le_max' _ _ (z7 jh wU))⟩
      · have xa := (jv x).mpr ⟨(bd w₁).1.trans (jp ▸ hx.1), hx.2.trans_le (jm ▸ (bd w₂).2)⟩
        obtain ⟨w, hw⟩ := cj cm xa.1 (show x.1 < seq r by omega)
        have := (him w x).mp hw
        have il : ∀ {s t}, s ≠ t → im s < im t + ln t → im s < im t := fun {s _} ne _ =>
          (dj _ _ ne).elim (fun _ => by have := lp s; omega) fun _ => by omega
        have c1 := ((hc w₁).mp (z1.mp m1).2).1
        have c2 := ((hc w₂).mp (z1.mp m2).2).2; obtain ⟨uw, wv⟩ := (hc w).mpr
          ⟨(eq_or_ne w₁ w).elim (· ▸ c1) fun ne => (c1.trans_lt ((jj _ _).mpr
            (il ne ((jp.symm ▸ hx.1).trans_lt this.2)))).le,
           (eq_or_ne w w₂).elim (· ▸ c2) fun ne => (zJ.mp ((jj _ _).mpr
            (il ne (this.1.trans_lt (jm.symm ▸ hx.2))))).trans c2⟩
        exact ⟨(Fin.le_def.mp (cm.monotone (show fu ≤ w.castSucc from uw))).trans hw.1,
          hw.2.trans_le (cm.monotone (show w.succ ≤ fv from wv))⟩
    have sv : seq u < seq v := cm (show fu < fv from jr)
    have h1 := dA π ((jc v).2.trans hb) fun x x1 x2 => (ct x).mp ⟨x1, x2⟩
    have h2 := dA π.symm ((jm ▸ (bd w₂).2).trans hb) fun y y1 y2 =>
      (ct (π.symm y)).mpr (by simpa using ⟨y1, y2⟩)
    have h3 := (ct ⟨seq u, by have := (jc v).2; omega⟩).mp ⟨le_rfl, sv⟩
    by_contra hn
    have lv : seq v ≤ z (seq u) := by
      rcases eq_or_ne (seq u) a with e | e
      · have : u = 0 := not_ne_iff.mp fun h0 =>
          (zJ.mp (cm (show (0 : Fin _) < fu from Nat.pos_of_ne_zero h0))).ne' e
        have := jg v (by omega); simp only [z, e, ↓reduceIte]; omega
      · simp only [z, e, ↓reduceIte]; exact (jc v).2
    exact NT ((je _ (jg u (by omega))).2.2.2 _ sv lv
      ⟨lo, fun x => by rw [show lo + (seq v - seq u) = hi by omega]; exact ct x⟩)
      (cm (show (⟨u + 1, by omega⟩ : Fin (r + 1)) < fv by change u + 1 < v; omega))
  have r4 : 4 ≤ r := by_contra fun _ => by
    let e := finCongr (show r = 3 by omega)
    exact bC (e.symm.trans (σ.trans e)) ⟨by omega, fun x y hx hy ⟨c, hc⟩ => by
      have := jd.2 x y hx (by omega) ⟨c, fun w => by simpa [e] using hc (e w)⟩; omega⟩
  (by
  let g : yX n := ⟨r, cut, cm, σ, jd, bA r4 jd⟩; refine ⟨g, r4, rfl, jf, fun p pa pb => ?_⟩
  obtain ⟨u, hu⟩ := cj cm pa (show p.1.1.1 < seq r by have := zJ.mp p.2; omega)
  obtain ⟨v, hv⟩ := cj cm (pa.trans p.2.le) (show p.1.2.1 < seq r by omega)
  rcases zL (db cm hu.1 hv.2 p.2.le) with rfl | l
  · exact ⟨fun m => inr ⟨u, hu.1, hv.2, m⟩, fun h =>
      h.elim (fun m => (bV g p hu.1 hv.2 m).elim) fun k => k.choose_spec.2.2⟩
  · have := (him u p.1.1).mp hu; have := (him v p.1.2).mp hv
    have d := dj u v l.ne; dsimp only [ln] at d; refine ⟨fun m => inl (bb.mpr ⟨u, v, l, (jj v u).mpr
      (by have : (π p.1.2).1 < (π p.1.1).1 := a9.mp m; omega), hu, hv⟩), fun h => ?_⟩
    rcases h with m | ⟨_, w1, w2, _⟩
    · obtain ⟨_, _, _, q, a0, b0⟩ := bb.mp m
      rw [← aF cm hu a0, ← aF cm hv b0, jj] at q
      exact a9.mpr (show (π p.1.2).1 < (π p.1.1).1 by omega)
    · exact (l.ne ((aF cm hu ⟨w1, lt_trans p.2 w2⟩).trans
        (aF cm ⟨w1.trans p.2.le, w2⟩ hv))).elim)
private lemma gR {n : ℕ} {π : Perm (Fin n)} (hπ : π ≠ 1) :
  ∃ a b, a + 2 ≤ b ∧ b ≤ n ∧ (∀ i : Fin n, i.1 < a → π i = i) ∧
    dU π a b ∧ ∀ s, a < s → s < b → ¬ dU π a s := by
  classical
  have c : ∃ k, ∃ hk : k < n, π ⟨k, hk⟩ ≠ ⟨k, hk⟩ := by_contra fun h =>
    hπ (EX fun i => not_not.mp fun f => h ⟨i.1, i.2, f⟩)
  let a := Nat.find c; obtain ⟨al, ane⟩ := Nat.find_spec c
  have d : ∀ i : Fin n, i.1 < a → π i = i := fun i l =>
    not_not.mp fun h => Nat.find_min c l ⟨i.2, h⟩
  have e : ∃ b, a < b ∧ b ≤ n ∧ dU π a b := ⟨n, al, le_rfl, fun x => by
    simp only [x.2, (π x).2, and_true]
    exact ⟨fun _ => not_lt.mp fun l => by have := π.injective (d (π x) l); omega,
      fun _ => not_lt.mp fun l => by rw [d x l] at *; omega⟩⟩
  obtain ⟨ab, bn, fx⟩ := Nat.find_spec e
  exact ⟨a, Nat.find e, by_contra fun _ => ane (FX (show (π ⟨a, al⟩).1 = a by
    have := (fx ⟨a, al⟩).mp ⟨le_rfl, ab⟩; omega)), bn, d, fx,
    fun s l1 l2 h => Nat.find_min e l2 ⟨l1, l2.le.trans bn, h⟩⟩
open scoped Classical in
private lemma dn {n : ℕ} {π : Perm (Fin n)} {p q c : ℕ} (jj : p < q) (hq : q ≤ n)
  (je : ∀ x : Fin n, (p ≤ x.1 ∧ x.1 < q) ↔ (c ≤ (π x).1 ∧ (π x).1 < c + (q - p)))
  (jg : ∀ s, p < s → s < q →
    ¬ ∀ x : Fin n, (p ≤ x.1 ∧ x.1 < s) ↔ (c + (q - s) ≤ (π x).1 ∧ (π x).1 < c + (q - p)))
  {g : yX n} (jf : genInvSet g ⊆ permInvSet π)
  (jh : zK (permInvSet π \ genInvSet g)) :
  q ≤ (g.cut 0).1 ∨ (g.cut (last g.arity)).1 ≤ p ∨
  (p ≤ (g.cut 0).1 ∧ (g.cut (last g.arity)).1 ≤ q) ∨
  ∃ u : Fin g.arity, (g.cut u.castSucc).1 ≤ p ∧ q ≤ (g.cut u.succ).1 :=
  let G := genInvSet g; let I := yU π; have hG := am g
  have f : ∀ {y x₁ x₂ : Fin n}, y.1 < p ∨ q ≤ y.1 → p ≤ x₁.1 → x₁.1 < q →
      p ≤ x₂.1 → x₂.1 < q → bk G y x₁ → bk G y x₂ :=
    fun {y x₁ x₂} hyp a1 a2 b1 b2 hm => by
    by_contra hm2
    let p0 : Fin n := ⟨p, jj.trans_le hq⟩; let Q (z : Fin n) := ¬ (bk G y z ↔ bk G y p0)
    let T := (Ico p q).filter fun k => ∃ hk : k < n, Q ⟨k, hk⟩
    have ne : T.Nonempty := if h0 : bk G y p0 then
      ⟨x₂.1, z1.mpr ⟨mem_Ico.mpr ⟨b1, b2⟩, x₂.2, by simp [Q, h0, hm2]⟩⟩ else
      ⟨x₁.1, z1.mpr ⟨mem_Ico.mpr ⟨a1, a2⟩, x₁.2, by simp [Q, h0, hm]⟩⟩
    obtain ⟨jc, sl, qs⟩ := z1.mp (min'_mem T ne); set s := T.min' ne
    obtain ⟨ps, sq⟩ := mem_Ico.mp jc; have sp : p < s := lt_of_le_of_ne ps fun e =>
      (show (⟨s, sl⟩ : Fin n) = p0 from FX e.symm) ▸ qs <| Iff.rfl
    have := mt (je y).mpr (by omega); have := (je x₁).mp ⟨a1, a2⟩
    have bt : ∀ a b : Fin n, p ≤ a.1 → a < b → b.1 < q →
        ¬ (bk G y a ↔ bk G y b) → (π b).1 < (π a).1 := fun a b ha ab hb df => by
      have := (je a).mp ⟨ha, lt_trans ab hb⟩; have := (je b).mp ⟨ha.trans ab.le, hb⟩
      have pe : ∀ {u v} (l : u < v), bk G u v ↔ mkPosPair u v l ∈ G := fun l =>
        ⟨fun e => e.elim (fun ⟨_, m⟩ => m) fun ⟨r, _⟩ => absurd r l.not_gt, fun m => inl ⟨l, m⟩⟩
      have st : ∀ {u v w} (l1 : u < v) (l2 : v < w), mkPosPair u w (l1.trans l2) ∈ I →
          (¬ (mkPosPair u v l1 ∈ G ↔ mkPosPair u w (l1.trans l2) ∈ G) → (π w).1 < (π v).1) ∧
          (¬ (mkPosPair u w (l1.trans l2) ∈ G ↔ mkPosPair v w l2 ∈ G) → (π v).1 < (π u).1) :=
        fun l1 l2 mI => ⟨fun d => if m : mkPosPair _ _ (l1.trans l2) ∈ G then a9.mp
              (jf ((hG.2 _ _ _ l1 l2 m).resolve_left fun k => d (iff_of_true k m)))
            else a9.mp (zD.mp ((jh.2 _ _ _ l1 l2 (zD.mpr ⟨mI, m⟩)
              ).resolve_left fun k => d (iff_of_false (zD.mp k).2 m))).1,
           fun d => if m : mkPosPair _ _ (l1.trans l2) ∈ G then a9.mp
              (jf ((hG.2 _ _ _ l1 l2 m).resolve_right fun k => d (iff_of_true m k)))
            else a9.mp (zD.mp ((jh.2 _ _ _ l1 l2 (zD.mpr ⟨mI, m⟩)
              ).resolve_right fun k => d (iff_of_false m (zD.mp k).2))).1⟩
      rcases hyp with lt | ge
      · have ya : y < a := lt.trans_le ha
        obtain ⟨_, m0⟩ := (e7 jf hm).resolve_right
          fun ⟨l, _⟩ => NT a1 (lt_trans l lt)
        have : (π x₁).1 < (π y).1 := a9.mp m0
        exact (st ya ab (a9.mpr (show (π b).1 < (π y).1 by omega))).1
          (by rwa [pe ya, pe (ya.trans ab)] at df)
      · have j : b < y := hb.trans_le ge
        obtain ⟨_, m0⟩ := (e7 jf hm).resolve_left
          fun ⟨l, _⟩ => NT ge (lt_trans l a2)
        have : (π y).1 < (π x₁).1 := a9.mp m0
        exact (st ab j (a9.mpr (show (π y).1 < (π a).1 by omega))).2 fun e =>
          df ((Or.comm.trans (pe (ab.trans j))).trans ((e.trans (pe j).symm).trans Or.comm))
    have all : ∀ a b : Fin n, p ≤ a.1 → a.1 < s → s ≤ b.1 → b.1 < q → (π b).1 < (π a).1 :=
      fun a b c1 c2 d1 d2 => by
        have pa := not_not.mp fun hn => NT
          (min'_le T a.1 (z1.mpr ⟨mem_Ico.mpr ⟨c1, c2.trans sq⟩, a.2, hn⟩)) c2
        by_cases pb : bk G y b ↔ bk G y p0
        · let s0 : Fin n := ⟨s, sl⟩
          have sb : s0 < b := mk_lt_mk.mpr (lt_of_le_of_ne d1 fun e =>
            qs (by rwa [show (⟨s, sl⟩ : Fin n) = b from FX e]))
          exact (bt s0 b ps sb d2 fun e => qs (e.trans pb)).trans
            (bt a s0 c1 c2 sq fun e => qs (e.symm.trans pa))
        · exact bt a b c1 (c2.trans_le d1) d2 fun e => pb (e.symm.trans pa)
    refine jg s sp sq fun w => ⟨fun ⟨w1, w2⟩ => ?_, fun ⟨w1, w2⟩ => ?_⟩
    · have := (je w).mp ⟨w1, w2.trans sq⟩
      have := dA π hq fun b c1 c2 => ⟨((je b).mp ⟨ps.trans c1, c2⟩).1, all w b w1 w2 c1 c2⟩
      omega
    · have t := (je w).mpr ⟨by omega, w2⟩
      have := fun sw => dA π (sq.le.trans hq) fun a c1 c2 =>
        ⟨all a w c1 c2 sw t.2, ((je a).mp ⟨c1, c2.trans sq⟩).2⟩
      exact ⟨t.1, not_le.mp fun sw => by have := this sw; omega⟩
  (by
  by_contra hnot
  let M : Finset (Fin g.arity) := univ.filter fun u =>
    max p (g.cut u.castSucc).1 < min q (g.cut u.succ).1
  have rM : ∀ {u}, u ∈ M → ∃ x : Fin n, p ≤ x.1 ∧ x.1 < q ∧ aJ g.cut u x.1 := fun {u} hu => by
    have := (z1.mp hu).2
    exact ⟨⟨max p (g.cut u.castSucc).1, by omega⟩, le_max_left _ _, by dsimp only; omega,
      le_max_right _ _, by dsimp only; omega⟩
  have rN : ∀ {w}, w ∉ M → (bH g w).1 < p ∨ q ≤ (bH g w).1 := fun {w} t => by
    simp only [M, mem_filter, MU, true_and, not_lt] at t
    have := (af g w).2; dsimp only [bH] at *; omega
  rcases lt_or_ge M.card 2 with m1 | m2
  · obtain ⟨u, u1, u2⟩ := aE g (le_max_right p _) (by omega)
    have uM : u ∈ M := z1.mpr ⟨MU _, by omega⟩
    have nM : ∀ {v}, v ≠ u → v ∉ M := fun ne vM => not_le_of_gt m1
      (card_pair ne ▸ CL (insert_subset_iff.mpr ⟨vM, singleton_subset_iff.mpr uM⟩))
    obtain ⟨v, hv⟩ := bK g.quot_simple g.quot_ne_one u; obtain ⟨_, a1, a2, bu⟩ := rM uM
    have ho : ∃ z : Fin n, p ≤ z.1 ∧ z.1 < q ∧ (z.1 < (g.cut 0).1 ∨
        (g.cut (last g.arity)).1 ≤ z.1) :=
      if l : p < (g.cut u.castSucc).1 then
        ⟨⟨p, by omega⟩, le_rfl, jj, inl (by dsimp only; omega)⟩
      else by
        have : (g.cut u.succ).1 < q := not_le.mp fun r => hnot (inr (inr (inr ⟨u, not_lt.mp l, r⟩)))
        have jd : (g.cut u.succ).1 = (g.cut (last g.arity)).1 :=
          LA (c8 g u.succ).2 <| not_lt.mp fun r => by
            obtain ⟨w, w1, w2⟩ := aE g (c8 g u.succ).1 r; have := u1.trans_lt u2
            exact nM (fun e => (e ▸ w2).false) (z1.mpr ⟨MU _, by omega⟩)
        exact ⟨⟨(g.cut (last g.arity)).1, by omega⟩, by dsimp only; omega,
          by dsimp only; omega, inr le_rfl⟩
    obtain ⟨z, c1, c2, oz⟩ := ho; rcases f (rN (nM fun e => cK (e ▸ hv))) a1 a2 c1 c2
        ((bJ g (af g v) bu).mpr hv.symm) with ⟨l, m⟩ | ⟨l, m⟩ <;>
      (have s := bZ m; have := Fin.lt_def.mp l; dsimp only [mkPosPair] at s; omega)
  · by_cases ml : M.card < g.arity
    · refine aQ ((aK g).resolve_left (by omega))
        g.quot_simple M m2 ml fun w t => ?_
      exact if h : ∃ u ∈ M, bB g.quot w u then
        let ⟨u₁, m₁, e⟩ := h; inl fun u₂ m₂ => by
          obtain ⟨_, a1, a2, b1⟩ := rM m₁; obtain ⟨_, c1, c2, b2⟩ := rM m₂
          exact (bJ g (af g w) b2).mp
            (f (rN t) a1 a2 c1 c2 ((bJ g (af g w) b1).mpr e))
      else inr fun u m e => h ⟨u, m, e⟩
    · have aM : ∀ u, u ∈ M := fun u => eq_univ_of_card M
        (LA (card_le_univ M) (by rwa [FF, ← not_lt])) ▸ MU u
      have := g.quot_simple.1
      have hy : ∃ (u : Fin g.arity) (y : Fin n), (y.1 < p ∨ q ≤ y.1) ∧ aJ g.cut u y.1 :=
        if l : (g.cut 0).1 < p then
          ⟨⟨0, by omega⟩, bH g ⟨0, by omega⟩, inl l, af g _⟩
        else let ⟨u, y, ey, hu⟩ := gZ g; ⟨u, y, inr (by omega), hu⟩
      obtain ⟨u, y, yp, yu⟩ := hy; obtain ⟨v, hv⟩ := bK g.quot_simple g.quot_ne_one u
      obtain ⟨_, a1, a2, bu⟩ := rM (aM u); obtain ⟨_, c1, c2, bv⟩ := rM (aM v)
      exact cK ((bJ g yu bu).mp (f yp c1 c2 a1 a2 ((bJ g yu bv).mpr hv))))
private lemma dp {n : ℕ} {A B C : Finset (yV n)}
  (hAB : zK (A ∪ B)) (hAC : zK (A ∪ C)) (hBC : zK (B ∪ C)) :
  zK (A ∪ B ∪ C) :=
  have p {x} : x ∈ A ∪ B → x ∈ A ∪ B ∪ C := zH C
  have q {x} (h : x ∈ A ∪ C) : x ∈ A ∪ B ∪ C := (z2.mp h).elim (fun a => p (zH B a)) (zE _)
  have r {x} (h : x ∈ B ∪ C) : x ∈ A ∪ B ∪ C := (z2.mp h).elim (fun b => p (zE A b)) (zE _)
  (by
  refine ⟨fun i j k l m u v => ?_, fun i j k l m u =>
    (z2.mp u).elim (fun w => (hAB.2 i j k l m w).imp p p)
      fun c => (hAC.2 i j k l m (zE A c)).imp q q⟩
  rcases z2.mp u with u | c <;> rcases z2.mp v with v | d
  · exact p (hAB.1 i j k l m u v)
  · exact (z2.mp u).elim (fun a => q (hAC.1 i j k l m (zH C a)
      (zE A d))) fun b => r (hBC.1 i j k l m (zH C b)
        (zE B d))
  · exact (z2.mp v).elim (fun a => q (hAC.1 i j k l m (zE A c)
      (zH C a))) fun b => r (hBC.1 i j k l m (zE B c)
        (zH C b))
  · exact q (hAC.1 i j k l m (zE A c) (zE A d)))
private lemma g7 {n : ℕ} {A B : Finset (yV n)} (hA : zK A) (hB : zK B)
  (h1 : ∀ i j k l1 l2, mkPosPair i j l1 ∈ A → mkPosPair j k l2 ∈ B →
    mkPosPair i k (l1.trans l2) ∈ A ∪ B)
  (h2 : ∀ i j k l1 l2, mkPosPair i j l1 ∈ B → mkPosPair j k l2 ∈ A →
    mkPosPair i k (l1.trans l2) ∈ A ∪ B) : zK (A ∪ B) :=
  ⟨fun i j k l1 l2 a b => (mem_union.mp a).elim
    (fun r => (mem_union.mp b).elim (fun s => zH _ (hA.1 i j k l1 l2 r s))
      (h1 i j k l1 l2 r))
    fun r => (mem_union.mp b).elim (h2 i j k l1 l2 r)
      fun s => zE _ (hB.1 i j k l1 l2 r s),
   fun i j k l1 l2 m => (mem_union.mp m).elim
    (fun r => (hA.2 i j k l1 l2 r).imp (zH _) (zH _))
    fun r => (hB.2 i j k l1 l2 r).imp (zE _) (zE _)⟩
private inductive CanonDiamond {n : ℕ} (π : Perm (Fin n)) (g₀ g : yX n) : Prop
  | eq : g = g₀ → CanonDiamond π g₀ g
  | disj : Disjoint (genInvSet g) (genInvSet g₀) →
      zK (yU π \ (genInvSet g ∪ genInvSet g₀)) → CanonDiamond π g₀ g
  | r2Right (c₀ c₁ c₂ c₃ : Fin (n + 1)) (h01 : c₀ < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) :
      g = blockGen c₀ c₁ c₂ h01 h12 →
      genInvSet (blockGen c₀ c₂ c₃ (lt_trans h01 h12) h23) ⊆ yU π \ genInvSet g →
      zK (yU π \ (genInvSet g ∪
        genInvSet (blockGen c₀ c₂ c₃ (lt_trans h01 h12) h23))) →
      (c₃.1 - c₁.1 < (g₀.cut 2).1 - c₁.1 ∨ blockGen c₀ c₁ c₃ h01 (lt_trans h12 h23) = g₀ ∨
        (∃ s₁ : Fin (n + 1), ∃ (hs1 : c₀ < s₁) (hs2 : s₁ < c₁),
          g₀ = blockGen c₀ s₁ c₃ hs1 (lt_trans hs2 (lt_trans h12 h23)) ∧
          genInvSet (blockGen c₀ s₁ c₁ hs1 hs2) ⊆
            yU π \ genInvSet (blockGen c₀ c₁ c₃ h01 (lt_trans h12 h23)) ∧
          zK (yU π \ (genInvSet (blockGen c₀ c₁ c₃ h01 (lt_trans h12 h23)) ∪
              genInvSet (blockGen c₀ s₁ c₁ hs1 hs2))))) →
      CanonDiamond π g₀ g
  | r2Left (c₀ c₁ c₂ c₃ : Fin (n + 1)) (h01 : c₀ < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) :
      g = blockGen c₀ c₂ c₃ (lt_trans h01 h12) h23 → g₀ = blockGen c₀ c₁ c₃ h01 (lt_trans h12 h23) →
      genInvSet (blockGen c₀ c₁ c₂ h01 h12) ⊆ yU π \ genInvSet g →
      zK (yU π \ (genInvSet g ∪ genInvSet (blockGen c₀ c₁ c₂ h01 h12))) →
      CanonDiamond π g₀ g
  | r3 : (hr : 4 ≤ g.arity) → genInvSet (genRev g) ⊆ yU π \ genInvSet g →
      zK (yU π \ (genInvSet g ∪ genInvSet (genRev g))) →
      (∀ (h01 : g.cut 0 < g.cut ⟨1, by omega⟩)
         (h1r : g.cut ⟨1, by omega⟩ < g.cut (last g.arity)),
        let b0 := blockGen (g.cut 0) (g.cut ⟨1, by omega⟩) (g.cut (last g.arity)) h01 h1r
        genInvSet b0 ⊆ genInvSet g ∪ genInvSet (genRev g) ∧
        zK (yU π \ genInvSet b0)) →
      CanonDiamond π g₀ g
private lemma gk {n : ℕ} {π : Perm (Fin n)} {a b : ℕ} {g₀ g : yX n}
  (c0 : (g₀.cut 0).1 = a) (cr : (g₀.cut (last g₀.arity)).1 = b)
  (hi : ∀ p : yV n, a ≤ p.1.1.1 → p.1.2.1 < b → (p ∈ permInvSet π ↔ p ∈ genInvSet g₀ ∨
    ∃ u : Fin g₀.arity, (g₀.cut u.castSucc).1 ≤ p.1.1.1 ∧ p.1.2.1 < (g₀.cut u.succ).1 ∧
      p ∈ permInvSet π))
  (sub : genInvSet g ⊆ permInvSet π) (ga : a ≤ (g.cut 0).1)
  (gb : (g.cut (last g.arity)).1 ≤ b) (jc : genInvSet g₀ ⊆ genInvSet g) : g = g₀ :=
  have d : (g.cut 0).1 = a := LA
    (let ⟨_, m, e⟩ := (eH g₀).1; c0 ▸ e ▸ (bZ (jc m)).1) ga
  have f : (g.cut (last g.arity)).1 = b := LA gb
    (let ⟨_, m, e⟩ := (eH g₀).2; by have := (bZ (jc m)).2; omega)
  have c : ∀ {p : yV n} {s t}, s ≠ t → aJ g₀.cut s p.1.1.1 → aJ g₀.cut t p.1.2.1 →
      p ∈ genInvSet g → p ∈ genInvSet g₀ := fun {p _ _} ne hs ht m =>
    ((hi p (d ▸ (bZ m).1) (f ▸ (bZ m).2)).mp (sub m)).resolve_right
      fun ⟨_, u1, u2, _⟩ => ne ((aF g₀.cut_strictMono hs ⟨u1, lt_trans p.2 u2⟩).trans
        (aF g₀.cut_strictMono ⟨u1.trans p.2.le, u2⟩ ht))
  (by
  refine cA n (Subset.antisymm (fun p h =>
    ((hi p (d ▸ (bZ h).1) (f ▸ (bZ h).2)).mp (sub h)).resolve_right
      fun ⟨t, t1, t2, _⟩ => ?_) jc)
  obtain ⟨u, v, uv, _, _, _, _, _⟩ := ah.mp h; let M : Finset (Fin g.arity) := univ.filter fun w =>
    max (g₀.cut t.castSucc).1 (g.cut w.castSucc).1 < min (g₀.cut t.succ).1 (g.cut w.succ).1
  have j : ∀ {z}, z ∈ M → ∃ x : Fin n, aJ g₀.cut t x.1 ∧ aJ g.cut z x.1 := fun {z} hz => by
    have := (z1.mp hz).2; have := (g.cut z.succ).2
    exact ⟨⟨_, by omega⟩, ⟨le_max_left _ _, by dsimp only; omega⟩,
      le_max_right _ _, by dsimp only; omega⟩
  have k : 2 ≤ M.card := by
    have := zJ.mp p.2; exact card_pair uv.ne ▸ CL (insert_subset_iff.mpr
      ⟨z1.mpr ⟨MU _, by omega⟩, singleton_subset_iff.mpr (z1.mpr ⟨MU _, by omega⟩)⟩)
  have r : M.card < g.arity := by
    obtain ⟨s, hs⟩ := bK g₀.quot_simple g₀.quot_ne_one t
    obtain ⟨w, y⟩ := aE g (d.symm ▸ c0 ▸ (c8 g₀ s.castSucc).1)
      ((af g₀ s).2.trans_le (f.symm ▸ cr ▸ (c8 g₀ s.succ).2))
    suffices M.card < (univ : Finset (Fin g.arity)).card by rwa [card_fin] at this
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ M, fun e => ?_⟩)
    obtain ⟨_, xt, xw⟩ := j (e ▸ MU w); exact cK ((bJ g xw y).mp
      (e7 jc ((bJ g₀ xt (af g₀ s)).mpr hs)))
  refine aQ ((aK g).resolve_left (by omega))
    g.quot_simple M k r fun w wn => ?_
  obtain ⟨s, hs⟩ := aE g₀ (c0.symm ▸ d ▸ (c8 g w.castSucc).1)
    ((af g w).2.trans_le (cr.symm ▸ f ▸ (c8 g w.succ).2))
  have ne : s ≠ t := fun e => wn (z1.mpr
    ⟨MU _, by subst e; have := (af g w).2; dsimp only [bH] at *; omega⟩)
  have eq : ∀ z ∈ M, bB g.quot w z ↔ bB g₀.quot s t := fun z hz => by
    obtain ⟨_, xt, xz⟩ := j hz; exact (bJ g (af g w) xz).symm.trans
      ⟨fun e => (bJ g₀ hs xt).mp (e.imp (fun ⟨l, m⟩ => ⟨l, c ne hs xt m⟩)
        fun ⟨l, m⟩ => ⟨l, c ne.symm xt hs m⟩),
       fun q => e7 jc ((bJ g₀ hs xt).mpr q)⟩
  exact (Classical.em _).imp (fun q z hz => (eq z hz).mpr q) fun q z hz => mt (eq z hz).mp q)
private lemma h6 {n : ℕ} {I A B : Finset (yV n)} (c : zK (I \ A))
  (d : zK (I \ B)) {i j k : Fin n} (l1 : i < j) (l2 : j < k)
  (a : mkPosPair i j l1 ∈ I \ (A ∪ B)) (b : mkPosPair j k l2 ∈ I \ (A ∪ B)) :
  mkPosPair i k (l1.trans l2) ∈ I \ (A ∪ B) := by
  simp only [mem_sdiff, mem_union, not_or] at a b ⊢; have r := zD.mp
    (c.1 i j k l1 l2 (zD.mpr ⟨a.1, a.2.1⟩) (zD.mpr ⟨b.1, b.2.1⟩))
  exact ⟨r.1, r.2, (zD.mp (d.1 i j k l1 l2 (zD.mpr ⟨a.1, a.2.2⟩)
    (zD.mpr ⟨b.1, b.2.2⟩))).2⟩
private lemma gJ {n : ℕ} {I A B : Finset (yV n)} {p q : yV n}
  (h : p ∈ I \ A ∨ q ∈ I \ A) (hp : p ∉ B) (hq : q ∉ B) : p ∈ I \ (A ∪ B) ∨ q ∈ I \ (A ∪ B) :=
  h.imp (fun m => zD.mpr ⟨(zD.mp m).1, notMem_union.mpr ⟨(zD.mp m).2, hp⟩⟩)
    fun m => zD.mpr ⟨(zD.mp m).1, notMem_union.mpr ⟨(zD.mp m).2, hq⟩⟩
private lemma gK {n : ℕ} {I S : Finset (yV n)} (hI : zK I) {b : ℕ}
  (hS : ∀ {p}, p ∈ S → p.1.2.1 < b) {i j k : Fin n} (l1 : i < j) (l2 : j < k)
  (m : mkPosPair i k (l1.trans l2) ∈ I) (bi : b ≤ i.1) :
  mkPosPair i j l1 ∈ I \ S ∨ mkPosPair j k l2 ∈ I \ S :=
  (hI.2 i j k l1 l2 m).imp
    (fun r => zD.mpr ⟨r, fun g => NT bi (lt_trans l1 (hS g))⟩)
    fun r => zD.mpr ⟨r, fun g => NT (bi.trans l1.le) (lt_trans l2 (hS g))⟩
private lemma fG {r : ℕ} {σ : Perm (Fin r)} (hs : yK σ) (k : σ ≠ 1)
  (u : Fin r) (hu : 0 < u.1) (j : ∀ v w, v < u → u ≤ w → σ v < σ w) : False :=
  have lt : ∀ y < u, σ y < u := fun y l => not_le.mp fun g => by
    have := dA σ le_rfl (a := u.1) (c := (σ y).1 + 1) (d := r)
      fun w w1 _ => ⟨j y w l (Fin.le_def.mpr w1), (σ w).2⟩
    have := Fin.le_def.mp g; omega
  have im : (Iio u).image σ = Iio u := eq_of_subset_of_card_le
    (fun _ z => let ⟨y, m, e⟩ := z3.mp z; e ▸ mem_Iio.mpr (lt y (mem_Iio.mp m)))
    (by rw [CI _ σ.injective])
  (by
  by_cases f : 2 ≤ u.1
  · refine absurd (hs.2 0 u.1 hu u.2.le ⟨0, fun x => ?_⟩) (by omega)
    simp only [Nat.zero_le, true_and, Nat.zero_add]; refine ⟨lt x, fun h => ?_⟩
    have m : σ x ∈ (Iio u).image σ := by rw [im]; exact mem_Iio.mpr h
    obtain ⟨_, b, e⟩ := z3.mp m; rw [← σ.injective e]; exact Fin.lt_def.mp (mem_Iio.mp b)
  · let z : Fin r := ⟨0, hu.trans u.2⟩
    obtain ⟨v, ⟨l, q⟩ | ⟨l, _⟩⟩ := bK hs k z
    · exact lt_asymm q (j z v hu (show u.1 ≤ v.1 by change 0 < v.1 at l; omega))
    · exact absurd l (Nat.not_lt_zero _))
private lemma gS {r : ℕ} {σ : Perm (Fin r)} (hr : 4 ≤ r) (hs : yK σ)
  (x : Fin r) : ∃ u v, u < v ∧ σ v < σ u ∧ u ≠ x ∧ v ≠ x := by
  by_contra no
  have a : ∀ w, (w < x → σ x < σ w) ∧ (x < w → σ w < σ x) := fun w => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨t, ⟨l, q⟩ | ⟨l, q⟩⟩ := bK hs (bA hr hs) w
    · exact (eq_or_ne t x).elim (· ▸ q) fun ne => (no ⟨w, t, l, q, h.ne, ne⟩).elim
    · exact (no ⟨t, w, l, q, (l.trans h).ne, h.ne⟩).elim
    · exact (no ⟨w, t, l, q, h.ne', (h.trans l).ne'⟩).elim
    · exact (eq_or_ne t x).elim (· ▸ q) fun ne => (no ⟨t, w, l, q, ne, h.ne'⟩).elim
  have b := aH hs; obtain ⟨v, ⟨l, q⟩ | ⟨l, q⟩⟩ := bK b (bA hr b) x
  · have := zJ.mp ((a v).2 l); change r - 1 - (σ v).1 < r - 1 - (σ x).1 at q; omega
  · have := zJ.mp ((a v).1 l); change r - 1 - (σ x).1 < r - 1 - (σ v).1 at q; omega
open scoped Classical in
private lemma cE {n : ℕ} {π : Perm (Fin n)} (hπ : π ≠ 1) :
  ∃ g₀ : yX n, genInvSet g₀ ⊆ permInvSet π ∧ zK (permInvSet π \ genInvSet g₀) ∧
    ∀ g : yX n, genInvSet g ⊆ permInvSet π →
      zK (permInvSet π \ genInvSet g) → CanonDiamond π g₀ g :=
  (gR hπ).elim fun a h => h.elim fun b ⟨ab2, bn, flt, jn, noA⟩ =>
  let I := yU π; have hI := a6 π
  have jG : ∀ x : Fin n, a ≤ x.1 → a ≤ (π x).1 := fun x _ =>
    not_lt.mp fun l => by have := π.injective (flt (π x) l); omega
  have jj : ∀ p ∈ I, (a ≤ p.1.1.1 ∧ p.1.2.1 < b) ∨ b ≤ p.1.1.1 := fun p hp => by
    have l : (π p.1.2).1 < (π p.1.1).1 := a9.mp hp; have pa : a ≤ p.1.1.1 := not_lt.mp fun h => by
      rw [flt p.1.1 h] at l; rcases lt_or_ge p.1.2.1 a with r | r
      · rw [flt p.1.2 r] at l; exact lt_asymm p.2 l
      · have := jG p.1.2 r; omega
    refine (lt_or_ge p.1.1.1 b).imp (fun pb => ⟨pa, not_le.mp fun _ => ?_⟩) id
    have := (jn p.1.1).mp ⟨pa, pb⟩; have := mt (jn p.1.2).mpr (by omega)
    have := jG p.1.2 (pa.trans p.2.le); omega
  have jH : ∀ {g₀ g : yX n}, (g₀.cut (last g₀.arity)).1 ≤ b → b ≤ (g.cut 0).1 →
      zK (I \ genInvSet g₀) → zK (I \ genInvSet g) →
      CanonDiamond π g₀ g := fun {g₀ g} h0b hgb r0 rg => by
    have s0 : ∀ {p}, p ∈ genInvSet g₀ → p.1.2.1 < b := fun m => (bZ m).2.trans_le h0b
    have sg : ∀ {p}, p ∈ genInvSet g → b ≤ p.1.1.1 := fun m => hgb.trans (bZ m).1
    refine CanonDiamond.disj
      (DL.mpr fun p pg p0 => NT (sg pg) (lt_trans p.2 (s0 p0)))
      ⟨fun _ _ _ l1 l2 => h6 rg r0 l1 l2, fun i j k l1 l2 m => ?_⟩
    obtain ⟨p, np⟩ := zD.mp m; rcases jj _ p with ⟨_, kb⟩ | bi
    · exact union_comm (genInvSet g₀) (genInvSet g) ▸ gJ
        (r0.2 i j k l1 l2 (zD.mpr ⟨p, mt (zE _) np⟩))
        (fun r => NT (sg r) (lt_trans (l1.trans l2) kb))
        (fun r => NT (sg r) (lt_trans l2 kb))
    · exact gJ (rg.2 i j k l1 l2 (zD.mpr ⟨p, mt (zH _) np⟩))
        (fun r => NT bi (lt_trans l1 (s0 r)))
        (fun r => NT (bi.trans l1.le) (lt_trans l2 (s0 r)))
  have jJ : ∀ g : yX n, genInvSet g ⊆ I →
      (a ≤ (g.cut 0).1 ∧ (g.cut (last g.arity)).1 ≤ b) ∨ b ≤ (g.cut 0).1 := fun g sub => by
    have ga : a ≤ (g.cut 0).1 := by
      obtain ⟨p, m, e⟩ := (eH g).1; rcases jj p (sub m) with ⟨h, _⟩ | h <;> omega
    refine (lt_or_ge (g.cut 0).1 b).imp (fun gb => ⟨ga, not_lt.mp fun gt => ?_⟩) id
    have nc : ∀ {v w}, v < w → g.quot w < g.quot v →
        (g.cut w.succ).1 ≤ b ∨ b ≤ (g.cut v.castSucc).1 := fun {v w} l q => by
      obtain ⟨y, ey, hy⟩ := gj g w
      have ly : bH g v < y := (af g v).2.trans_le ((aR g l).trans hy.1); rcases jj _ (sub (ah.mpr
          ⟨v, w, l, q, le_rfl, (af g v).2, hy.1, hy.2⟩ : mkPosPair _ y ly ∈ _)) with
        ⟨_, h⟩ | h
      · change y.1 < b at h; omega
      · exact inr h
    obtain ⟨u, u1, u2⟩ := aE g gb.le gt
    have ub : (g.cut u.castSucc).1 = b := LA u1 <| not_lt.mp fun _ => by
      obtain ⟨v, ⟨l, q⟩ | ⟨l, q⟩⟩ := bK g.quot_simple g.quot_ne_one u <;>
        (have := aR g l; have := (af g v).2
         dsimp only [bH] at this; rcases nc l q with h | h <;> omega)
    exact fG g.quot_simple g.quot_ne_one u
      (Nat.pos_of_ne_zero fun e => gb.ne
        ((congrArg (fun k => (g.cut k).1) (show u.castSucc = 0 from FX e)).symm.trans ub))
      fun v w hv hw => lt_of_le_of_ne (not_lt.mp fun q => by
        have := aR g hv; have r1 := (af g v).2; have r2 := (af g w).2
        have : (g.cut u.castSucc).1 ≤ (g.cut w.castSucc).1 := (yC g).monotone hw
        dsimp only [bH] at r1 r2; rcases nc (hv.trans_le hw) q with h | h <;> omega)
        (g.quot.injective.ne (hv.trans_le hw).ne)
  if jx : ∃ s, fF π a s b then jx.elim fun sw jm =>
    have _ : a < sw := jm.1; have _ : sw < b := jm.2.1
    let SC : Finset (Fin (n + 1)) := univ.filter fun s => s.1 = a ∨ s.1 = b ∨ fF π a s.1 b
    let m := SC.card - 1
    have m2 : 2 ≤ m := by
      have h : ({⟨a, by omega⟩, ⟨sw, by omega⟩, ⟨b, by omega⟩} : Finset (Fin (n + 1))).card ≤
          SC.card := CL (by simp [SC, insert_subset_iff, jm])
      rw [CN (by simp [Fin.ext_iff]; omega), card_pair (by simp [Fin.ext_iff]; omega)] at h; omega
    have cc : SC.card = m + 1 := by omega
    let sc := SC.orderEmbOfFin cc; have sm := sc.strictMono
    have jc : ∀ k, a ≤ (sc k).1 ∧ (sc k).1 ≤ b := fun k => by
      rcases (z1.mp (SC.orderEmbOfFin_mem cc k)).2 with h | h | ⟨h1, h2, _⟩
      · rw [h]; exact ⟨le_rfl, (jm.1.trans jm.2.1).le⟩
      · rw [h]; exact ⟨(jm.1.trans jm.2.1).le, le_rfl⟩
      · exact ⟨h1.le, h2.le⟩
    have jz : ∀ c ∈ SC, ∃ k, (sc k).1 = c.1 := fun c hc =>
      let ⟨k, e⟩ := (RO SC cc).symm ▸ mem_coe.mpr hc; ⟨k, congrArg Fin.val e⟩
    have jp : (sc 0).1 = a := LA (by
      obtain ⟨k, e⟩ := jz ⟨a, by omega⟩ (by simp [SC])
      exact (Fin.le_def.mp (sc.monotone (Fin.zero_le k))).trans e.le) (jc 0).1
    have je : (sc (last m)).1 = b := LA (jc _).2 (by
      obtain ⟨k, e⟩ := jz ⟨b, by omega⟩ (by simp [SC])
      exact e.ge.trans (sc.monotone (Fin.le_last k)))
    have jA : ∀ k (x : Fin n),
        a ≤ x.1 ∧ x.1 < (sc k).1 ↔ a + b - (sc k).1 ≤ (π x).1 ∧ (π x).1 < b := fun k x => by
      rcases (z1.mp (SC.orderEmbOfFin_mem cc k)).2 with h | h | ⟨_, _, hs⟩
      · rw [h]; omega
      · rw [h, show a + b - b = a by omega]; exact jn x
      · exact hs x
    have jB : ∀ t (x : Fin n), aJ sc t x.1 ↔ a + b - (sc t.succ).1 ≤ (π x).1 ∧
        (π x).1 < a + b - (sc t.succ).1 + ((sc t.succ).1 - (sc t.castSucc).1) := fun t x => by
      have : (sc t.castSucc).1 < (sc t.succ).1 := sm Fin.castSucc_lt_succ
      have := jc t.castSucc; have := jc t.succ
      have := jA t.castSucc x; have := jA t.succ x; dsimp only [aJ]; omega
    have jS : ∀ (t : Fin m) s, (sc t.castSucc).1 < s → s < (sc t.succ).1 →
        ¬ ∀ x : Fin n, (sc t.castSucc).1 ≤ x.1 ∧ x.1 < s ↔
          a + b - (sc t.succ).1 + ((sc t.succ).1 - s) ≤ (π x).1 ∧
            (π x).1 < a + b - (sc t.succ).1 + ((sc t.succ).1 - (sc t.castSucc).1) :=
      fun t s h1 h2 hc => by
        have := jc t.castSucc; have := jc t.succ; obtain ⟨k, e⟩ := jz ⟨s, by omega⟩ (by
          simp only [SC, mem_filter, MU, true_and]; refine inr (inr ⟨by omega, by omega,
            fun x => by have := jA t.castSucc x; have := hc x; omega⟩))
        change (sc k).1 = s at e; have l1 : t.1 < k.1 := sc.lt_iff_lt.mp (zJ.mpr (e.symm ▸ h1))
        have l2 : k.1 < t.1 + 1 := sc.lt_iff_lt.mp (zJ.mpr (e.symm ▸ h2)); omega
    have jd : ∀ {p : yV n} {t₁ t₂}, t₁ < t₂ → aJ sc t₁ p.1.1.1 → aJ sc t₂ p.1.2.1 →
        p ∈ I := fun {p t₁ t₂} l h1 h2 => by
      have := (jB t₁ p.1.1).mp h1; have := (jB t₂ p.1.2).mp h2; have := dF sm l
      have := h1.1.trans_lt h1.2; have := h2.1.trans_lt h2.2
      have := jc t₁.castSucc; have := jc t₂.succ
      exact a9.mpr (show (π p.1.2).1 < (π p.1.1).1 by omega)
    have jC : ∀ {i j k : Fin n} (l1 : i < j) (l2 : j < k), a ≤ i.1 → k.1 < b →
        ∃ t₁ t₂ t₃, t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ aJ sc t₁ i.1 ∧ aJ sc t₂ j.1 ∧ aJ sc t₃ k.1 :=
      fun l1 l2 ia kb => by
        obtain ⟨t₁, h1⟩ := cj sm (jp.symm ▸ ia) (je.symm ▸ lt_trans (l1.trans l2) kb)
        obtain ⟨t₂, h2⟩ := cj sm (jp.symm ▸ ia.trans l1.le) (je.symm ▸ lt_trans l2 kb)
        obtain ⟨t₃, h3⟩ := cj sm (jp.symm ▸ ia.trans (l1.trans l2).le) (je.symm ▸ kb)
        exact ⟨t₁, t₂, t₃, db sm h1.1 h2.2 l1.le, db sm h2.1 h3.2 l2.le, h1, h2, h3⟩
    let al (S : Finset (yV n)) := ∀ p ∈ S, a ≤ p.1.1.1 ∧ p.1.2.1 < b ∧
      ∀ {t₁ t₂} (q : yV n), aJ sc t₁ p.1.1.1 → aJ sc t₂ p.1.2.1 →
        aJ sc t₁ q.1.1.1 → aJ sc t₂ q.1.2.1 → t₁ < t₂ ∧ q ∈ S
    have jf : ∀ (f : yX n), (∀ k, ∃ i, f.cut k = sc i) → al (genInvSet f) := fun f hf p hp => by
        have tr : ∀ {t i x y}, aJ sc t x → aJ sc t y →
            ((sc i).1 ≤ x → i ≤ t.castSucc ∧ (sc i).1 ≤ y) ∧
            (x < (sc i).1 → t.succ ≤ i ∧ y < (sc i).1) := fun {t i _ _} a1 b1 =>
          ⟨fun h => have l := Nat.le_of_lt_succ (sc.lt_iff_lt.mp (show sc i < sc t.succ from
              h.trans_lt a1.2)); ⟨l, (Fin.le_def.mp (sc.monotone l)).trans b1.1⟩,
           fun h => have l : t.succ ≤ i := sc.lt_iff_lt.mp (show sc t.castSucc < sc i from
              a1.1.trans_lt h); ⟨l, b1.2.trans_le (sc.monotone l)⟩⟩
        obtain ⟨u, v, l, q, c1, c2, d1, d2⟩ := ah.mp hp
        obtain ⟨i1, e1⟩ := hf u.castSucc; obtain ⟨i2, e2⟩ := hf u.succ
        obtain ⟨j1, e3⟩ := hf v.castSucc; obtain ⟨j2, e4⟩ := hf v.succ
        rw [e1] at c1; rw [e2] at c2; rw [e3] at d1; rw [e4] at d2
        refine ⟨(jc i1).1.trans c1, d2.trans_le (jc j2).2, fun {t₁ t₂} _ a1 a2 b1 b2 => ?_⟩
        have r2 := (tr a1 b1).2 c2; have r3 := (tr a2 b2).1 d1
        have : i2 ≤ j1 := sc.le_iff_le.mp (e2 ▸ e3 ▸ aR f l)
        exact ⟨show t₁.1 < t₂.1 from lt_of_lt_of_le r2.1 (this.trans r3.1), ah.mpr
          ⟨u, v, l, q, e1 ▸ ((tr a1 b1).1 c1).2, e2 ▸ r2.2, e3 ▸ r3.2, e4 ▸ ((tr a2 b2).2 d2).2⟩⟩
    have jD : ∀ {A B}, al A → al B → al (A ∪ B) := fun hA hB p m => (z2.mp m).elim
      (fun r => ⟨(hA p r).1, (hA p r).2.1, fun q a1 a2 b1 b2 =>
        ((hA p r).2.2 q a1 a2 b1 b2).imp_right (zH _)⟩)
      fun r => ⟨(hB p r).1, (hB p r).2.1, fun q a1 a2 b1 b2 =>
        ((hB p r).2.2 q a1 a2 b1 b2).imp_right (zE _)⟩
    have jq : ∀ {x y z} (l1 : x < y) (l2 : y < z),
        al (genInvSet (blockGen (sc x) (sc y) (sc z) (sm l1) (sm l2))) :=
      fun {x y z} _ _ => jf _ fun | 0 => ⟨x, rfl⟩ | 1 => ⟨y, rfl⟩ | 2 => ⟨z, rfl⟩
    have jh : ∀ {S}, al S → zK S → S ⊆ I ∧ zK (I \ S) := fun {S} hS hSb => ⟨fun p m => by
        obtain ⟨pa, pb, f⟩ := hS p m
        obtain ⟨t₁, h1⟩ := cj sm (jp.symm ▸ pa) (je.symm ▸ lt_trans p.2 pb)
        obtain ⟨t₂, h2⟩ := cj sm (jp.symm ▸ pa.trans p.2.le) (je.symm ▸ pb)
        exact jd (f p h1 h2 h1 h2).1 h1 h2,
       fun i j k l1 l2 m1 m2 => zD.mpr ⟨hI.1 i j k l1 l2 (zD.mp m1).1
        (zD.mp m2).1, fun m => by
          obtain ⟨ia, kb, f⟩ := hS _ m; obtain ⟨t₁, t₂, t₃, d1, d2, h1, h2, h3⟩ := jC l1 l2 ia kb
          rcases zL d1 with rfl | _
          · exact (zD.mp m2).2 (f _ h1 h3 h2 h3).2
          · rcases zL d2 with rfl | _
            · exact (zD.mp m1).2 (f _ h1 h3 h1 h2).2
            · exact (hSb.2 i j k l1 l2 m).elim (zD.mp m1).2 (zD.mp m2).2⟩,
       fun i j k l1 l2 m => by
        obtain ⟨p, np⟩ := zD.mp m; rcases jj _ p with ⟨ia, kb⟩ | bi
        · obtain ⟨t₁, t₂, t₃, d1, d2, h1, h2, h3⟩ := jC l1 l2 ia kb
          rcases zL d1 with rfl | a1
          · rcases zL d2 with rfl | a2
            · exact (hI.2 i j k l1 l2 p).imp
                (fun r => zD.mpr
                  ⟨r, fun g => ((hS _ g).2.2 (mkPosPair i j l1) h1 h2 h1 h2).1.false⟩)
                fun r => zD.mpr
                  ⟨r, fun g => ((hS _ g).2.2 (mkPosPair j k l2) h2 h3 h2 h3).1.false⟩
            · exact inr (zD.mpr
                ⟨jd a2 h2 h3, fun g => np ((hS _ g).2.2 _ h2 h3 h1 h3).2⟩)
          · rcases zL d2 with rfl | a2
            · exact inl (zD.mpr
                ⟨jd a1 h1 h2, fun g => np ((hS _ g).2.2 _ h1 h2 h1 h3).2⟩)
            · exact if g : mkPosPair i j l1 ∈ S then
                inr (zD.mpr ⟨jd a2 h2 h3, fun g' => np (hSb.1 i j k l1 l2 g g')⟩)
              else inl (zD.mpr ⟨jd a1 h1 h2, g⟩)
        · exact gK hI (fun g => (hS _ g).2.1) l1 l2 p bi⟩
    have jE : ∀ {x y z w} (l1 : x < y) (l2 : y < z) (l3 : z < w),
        let B1 := genInvSet (blockGen (sc x) (sc y) (sc z) (sm l1) (sm l2))
        let B2 := genInvSet (blockGen (sc x) (sc z) (sc w) (sm (l1.trans l2)) (sm l3))
        B2 ⊆ I \ B1 ∧ B1 ⊆ I \ B2 ∧ zK (I \ (B1 ∪ B2)) := fun l1 l2 l3 => by
      intro B1 B2; have dj : Disjoint B1 B2 := DL.mpr fun _ a b =>
        NT (a7.mp b).2.2.1 (a7.mp a).2.2.2
      have hb := jh (jD (jq l1 l2) (jq (l1.trans l2) l3)) <| g7
        (am _) (am _)
        (fun _ _ _ _ _ r s => by
          rw [a7] at r s; exact mem_union_right _ (a7.mpr
            ⟨r.1, lt_trans r.2.1 (sm l2), s.2.2⟩))
        fun _ _ _ _ _ r s => absurd (TR (a7.mp r).2.2.1
          (a7.mp s).2.1) (zJ.mp (sm l2)).not_gt
      exact ⟨subset_sdiff.mpr ⟨subset_union_right.trans hb.1, dj.symm⟩,
        subset_sdiff.mpr ⟨subset_union_left.trans hb.1, dj⟩, hb.2⟩
    let k1 : Fin (m + 1) := ⟨1, by omega⟩
    have jg : 0 < k1 := Nat.zero_lt_one; have ju : k1 < last m := show 1 < m by omega
    let g₀ := blockGen (sc 0) (sc k1) (sc (last m)) (sm jg) (sm ju)
    have jw := jh (jq jg ju) (am g₀); ⟨g₀, jw.1, jw.2, fun g sub rem => by
    rcases jJ g sub with ⟨ga, gb⟩ | gb; swap; · exact jH je.le gb jw.2 rem
    by_cases jK : ∃ t : Fin m, (sc t.castSucc).1 ≤ (g.cut 0).1 ∧
        (g.cut (last g.arity)).1 ≤ (sc t.succ).1
    · obtain ⟨t, t1, t2⟩ := jK
      have gs : ∀ {p}, p ∈ genInvSet g → aJ sc t p.1.1.1 ∧ aJ sc t p.1.2.1 := fun {p} m =>
        let ⟨r, s⟩ := bZ m; ⟨⟨t1.trans r, lt_of_lt_of_le (lt_trans p.2 s) t2⟩,
          ⟨(t1.trans r).trans p.2.le, s.trans_le t2⟩⟩
      have n0 : ∀ {p : yV n} {s}, aJ sc s p.1.1.1 → aJ sc s p.1.2.1 → p ∉ genInvSet g₀ :=
        fun a b m => ((jq jg ju _ m).2.2 _ a b a b).1.false
      have nG : ∀ {p : yV n} {r s}, r < s → aJ sc r p.1.1.1 → aJ sc s p.1.2.1 →
          p ∉ genInvSet g := fun l a b m =>
        l.ne ((aF sm a (gs m).1).trans (aF sm (gs m).2 b))
      refine CanonDiamond.disj (DL.mpr fun _ m => n0 (gs m).1 (gs m).2)
        ⟨fun _ _ _ l1 l2 => h6 rem jw.2 l1 l2, fun i j k l1 l2 m => ?_⟩
      obtain ⟨p, np⟩ := zD.mp m; rcases jj _ p with ⟨ia, kb⟩ | bi
      · obtain ⟨t₁, t₂, t₃, d1, d2, h1, h2, h3⟩ := jC l1 l2 ia kb
        rcases zL d1 with rfl | a1
        · rcases zL d2 with rfl | a2
          · exact gJ (rem.2 i j k l1 l2 (zD.mpr ⟨p, mt (zH _) np⟩))
              (n0 h1 h2) (n0 h2 h3)
          · exact inr (zD.mpr ⟨jd a2 h2 h3, notMem_union.mpr ⟨nG a2 h2 h3,
              fun r => np (zE _ ((jq jg ju _ r).2.2 _ h2 h3 h1 h3).2)⟩⟩)
        · exact inl (zD.mpr ⟨jd a1 h1 h2, notMem_union.mpr ⟨nG a1 h1 h2, fun r =>
            let s := a7.mp r; np (zE _ (a7.mpr
              ⟨s.1, s.2.1, s.2.2.1.trans l2.le, je.symm ▸ kb⟩))⟩⟩)
      · exact gK hI (fun r => (z2.mp r).elim (fun s => (gs s).2.2.trans_le (jc t.succ).2)
          fun s => je ▸ (a7.mp s).2.2.2) l1 l2 p bi
    · have jT : ∀ k, ∃ i, g.cut k = sc i := fun k => by
        have kb := c8 g k; rcases zL (kb.2.trans gb) with e | lt
        · exact ⟨last m, FX (e.trans je.symm)⟩
        · obtain ⟨t, t1, t2⟩ := cj sm (jp.symm ▸ ga.trans kb.1) (je.symm ▸ lt)
          refine (zL t1).elim (fun e => ⟨t.castSucc, FX e.symm⟩) fun gt => False.elim ?_
          rcases dn (sm (Fin.castSucc_lt_succ (i := t)))
              ((jc t.succ).2.trans bn) (jB t) (jS t) sub rem with h | h | h | ⟨u, u1, u2⟩
          · omega
          · omega
          · exact jK ⟨t, h⟩
          · rcases lt_or_ge k u.succ with l | l
            · have : (g.cut k).1 ≤ (g.cut u.castSucc).1 :=
                (yC g).monotone (Nat.le_of_lt_succ l); omega
            · have : (g.cut u.succ).1 ≤ (g.cut k).1 := (yC g).monotone l; omega
      choose idx hidx using jT
      have im : StrictMono idx := fun _ _ l =>
        sc.lt_iff_lt.mp (hidx _ ▸ hidx _ ▸ yC g l)
      by_cases i0 : k1 ≤ idx 0
      · have kg : ∀ {p}, p ∈ genInvSet g → (sc k1).1 ≤ p.1.1.1 := fun m =>
          (Fin.le_def.mp (sc.monotone i0)).trans ((hidx 0).symm ▸ (bZ m).1)
        refine CanonDiamond.disj
          (DL.mpr fun _ r s => NT (kg r) (a7.mp s).2.1)
          (jh (jD (jf g fun k => ⟨_, hidx k⟩) (jq jg ju)) <| g7
            (am g) (am g₀)
            (fun _ _ _ l1 _ r s => absurd ((kg r).trans_lt l1) (a7.mp s).2.1.not_gt)
            fun _ _ _ _ l2 r s => zE _ <| a7.mpr
              ⟨(a7.mp r).1, (a7.mp r).2.1,
               (a7.mp r).2.2.1.trans l2.le, je.symm ▸ (bZ s).2.trans_le gb⟩).2
      · have jN : idx 0 = 0 := FX (show (idx 0).1 = 0 by change ¬ 1 ≤ (idx 0).1 at i0; omega)
        rcases aK g with h2 | h4
        · let j1 := idx ⟨1, by omega⟩; let j2 := idx (last g.arity)
          have jr : 0 < j1 := jN ▸ im (show (0 : Fin _) < ⟨1, _⟩ from Nat.zero_lt_one)
          have jv : j1 < j2 := im (show ⟨1, _⟩ < last _ by change 1 < g.arity; omega)
          have ge : g = blockGen (sc 0) (sc j1) (sc j2) (sm jr) (sm jv) := (bS g h2).trans
              (fr ((hidx 0).trans (congrArg sc jN)) (hidx _) (hidx _))
          rcases zL (Fin.le_last j2) with e2 | l2m
          · rcases zL (show k1 ≤ j1 from jr) with e1 | lkj
            · exact CanonDiamond.eq (ge.trans (fr rfl (congrArg sc e1.symm) (congrArg sc e2)))
            · have js : j1 < last m := e2 ▸ jv
              have jF : g = blockGen (sc 0) (sc j1) (sc (last m)) (sm jr) (sm js) :=
                ge.trans (fr rfl rfl (congrArg sc e2))
              obtain ⟨_, s1, b12⟩ := jE jg lkj js
              exact CanonDiamond.r2Left _ _ _ _ (sm jg) (sm lkj) (sm js) jF rfl (jF ▸ s1)
                (by rwa [jF, union_comm])
          · obtain ⟨s2, _, b12⟩ := jE jr jv l2m
            refine CanonDiamond.r2Right _ _ _ _ (sm jr) (sm jv) (sm l2m) ge (ge ▸ s2) (ge ▸ b12)
              (inr <| (zL (show k1 ≤ j1 from jr)).imp
                (fun e => fr rfl (congrArg sc e.symm) rfl) fun lkj => ?_)
            obtain ⟨_, s1, b12'⟩ := jE jg lkj (jv.trans l2m)
            exact ⟨sc k1, sm jg, sm lkj, rfl, s1, by rwa [union_comm]⟩
        · have qr : (genRev g).quot = permRev g.quot := if_pos h4
          have jP : ∀ {u v}, g.quot u < g.quot v → (genRev g).quot v < (genRev g).quot u :=
            fun q => by
              rw [qr]; change g.arity - 1 - _ < g.arity - 1 - _; have := Fin.lt_def.mp q; omega
          have dj : Disjoint (genInvSet g) (genInvSet (genRev g)) := DL.mpr fun _ a b => by
              obtain ⟨u, v, _, q1, a0, b0⟩ := bb.mp a; obtain ⟨_, _, _, q2, c0, d0⟩ := bb.mp b
              cases aF (yC g) a0 c0; cases aF (yC g) b0 d0; exact lt_asymm (jP q1) q2
          have fl : ∀ p, p ∈ genInvSet g ∪ genInvSet (genRev g) ↔
              ∃ u v, u < v ∧ aJ g.cut u p.1.1.1 ∧ aJ g.cut v p.1.2.1 := fun _ => by
            simp only [mem_union, bb]; exact ⟨fun h => h.elim (fun ⟨u, v, l, _, r⟩ => ⟨u, v, l, r⟩)
              fun ⟨u, v, l, _, r⟩ => ⟨u, v, l, r⟩,
              fun ⟨u, v, l, r⟩ => (LG (g.quot.injective.ne l.ne)).elim
                (fun q => inr ⟨u, v, l, jP q, r⟩) fun q => inl ⟨u, v, l, q, r⟩⟩
          have hb := jh (jD (jf g fun k => ⟨_, hidx k⟩) (jf (genRev g) fun k => ⟨_, hidx k⟩))
            ⟨fun _ _ _ _ _ a b => by
              obtain ⟨u, v, l1, h1, h2⟩ := (fl _).mp a; obtain ⟨_, w, l2, jU, h3⟩ := (fl _).mp b
              cases aF (yC g) h2 jU; exact (fl _).mpr ⟨u, w, l1.trans l2, h1, h3⟩,
             fun _ _ _ l1 l2 m => by
              obtain ⟨u, w, l, h1, h3⟩ := (fl _).mp m
              obtain ⟨v, h2⟩ := aE g ((c8 g u.castSucc).1.trans
                (h1.1.trans l1.le)) (lt_of_lt_of_le (lt_trans l2 h3.2) (c8 g w.succ).2)
              exact (zL (db (yC g) h1.1 h2.2 l1.le)).elim
                (fun e => inr ((fl _).mpr ⟨u, w, l, e ▸ h2, h3⟩))
                fun lv => inl ((fl _).mpr ⟨u, v, lv, h1, h2⟩)⟩
          refine CanonDiamond.r3 h4 (subset_sdiff.mpr ⟨subset_union_right.trans hb.1, dj.symm⟩)
            hb.2 fun _ _ => ⟨fun p m => ?_, ?_⟩
          · obtain ⟨c1, c2, d1, d2⟩ := a7.mp m
            obtain ⟨v, hv⟩ := aE g ((c8 g ⟨1, by omega⟩).1.trans d1) d2
            exact (fl p).mpr ⟨⟨0, by omega⟩, v, Nat.pos_of_ne_zero fun e => by
              rw [show v = ⟨0, by omega⟩ from FX e] at hv; exact NT d1 hv.2, ⟨c1, c2⟩, hv⟩
          · refine (jh (jf _ fun k : Fin 3 => ?_) (am _)).2; rcases k with ⟨_ | _ | _ | _, _⟩
            exacts [⟨_, hidx 0⟩, ⟨_, hidx ⟨1, by omega⟩⟩, ⟨_, hidx (last g.arity)⟩, by omega]⟩
  else (gQ π ab2 bn jn noA fun s h => jx ⟨s, h⟩).elim fun g₀ ⟨jR, c0, cr, hi⟩ =>
    let G₀ := genInvSet g₀; have s0 : ∀ {p}, p ∈ G₀ → a ≤ p.1.1.1 ∧ p.1.2.1 < b := fun m =>
      ⟨c0 ▸ (bZ m).1, cr ▸ (bZ m).2⟩
    have jy : G₀ ⊆ I := fun p m => (hi p (s0 m).1 (s0 m).2).mpr (inl m)
    have jt : zK (I \ G₀) := ⟨fun i j k l1 l2 m1 m2 => zD.mpr ⟨hI.1 i j k l1 l2 (zD.mp m1).1
        (zD.mp m2).1, fun h => by
          obtain ⟨ia, kb⟩ := s0 h
          obtain ⟨_, r1, r2, _⟩ := ((hi (mkPosPair i j l1) ia (lt_trans l2 kb)).mp
            (zD.mp m1).1).resolve_left (zD.mp m1).2
          obtain ⟨_, s1, s2, _⟩ := ((hi (mkPosPair j k l2) (ia.trans l1.le) kb).mp
            (zD.mp m2).1).resolve_left (zD.mp m2).2
          cases aU g₀ (r1.trans l1.le) r2 s1 (lt_trans l2 s2)
          exact bV g₀ (mkPosPair i k (l1.trans l2)) r1 s2 h⟩,
       fun i j k l1 l2 m => by
        obtain ⟨p, np⟩ := zD.mp m; rcases jj _ p with ⟨ia, kb⟩ | bi
        · obtain ⟨_, u1, u2, _⟩ := ((hi _ ia kb).mp p).resolve_left np
          exact (hI.2 i j k l1 l2 p).imp
            (fun r => zD.mpr ⟨r, bV g₀ _ u1 (lt_trans l2 u2)⟩)
            fun r => zD.mpr ⟨r, bV g₀ _ (u1.trans l1.le) u2⟩
        · exact gK hI (fun g => (s0 g).2) l1 l2 p bi⟩
    ⟨g₀, jy, jt, fun g sub rem => by
    set G := genInvSet g; rcases jJ g sub with ⟨ga, gb⟩ | gb; swap; · exact jH cr.le gb jt rem
    by_cases dj : Disjoint G G₀
    · refine CanonDiamond.disj dj ⟨fun _ _ _ l1 l2 => h6 rem jt l1 l2, fun i j k l1 l2 m => ?_⟩
      obtain ⟨p, np⟩ := zD.mp m; rcases jj _ p with ⟨ia, kb⟩ | bi
      · obtain ⟨_, u1, u2, _⟩ := ((hi _ ia kb).mp p).resolve_left (mt (zE _) np)
        exact gJ (rem.2 i j k l1 l2 (zD.mpr ⟨p, mt (zH _) np⟩))
          (bV g₀ _ u1 (lt_trans l2 u2)) (bV g₀ _ (u1.trans l1.le) u2)
      · exact gK hI (fun r => (z2.mp r).elim (fun s => (bZ s).2.trans_le gb)
          fun s => (s0 s).2) l1 l2 p bi
    · classical
      have jf : ∀ {rep : Fin g₀.arity → Fin n}, (∀ w, aJ g₀.cut w (rep w).1) →
          ∀ {u₁ v₁ u₂ v₂}, u₁ < v₁ → u₂ < v₂ → g₀.quot v₁ < g₀.quot u₁ →
            g₀.quot v₂ < g₀.quot u₂ → ∀ l1 l2, mkPosPair (rep u₁) (rep v₁) l1 ∈ G →
              mkPosPair (rep u₂) (rep v₂) l2 ∈ G :=
        fun {rep} hr {_ _ _ _} h1 h2 q1 q2 l1 l2 m1 => fE g₀ jR rep hr
          (am g) rem disjoint_sdiff (fun {u v} h l => by
            rw [US sub]; refine ⟨fun q => jy (ah.mpr
              ⟨u, v, h, q, (hr u).1, (hr u).2, (hr v).1, (hr v).2⟩), fun q m => ?_⟩
            rcases (hi _ ((c0 ▸ (c8 g₀ u.castSucc).1).trans (hr u).1) ((hr v).2.trans_le
                (cr ▸ (c8 g₀ v.succ).2))).mp m with h0 | ⟨_, t1, t2, _⟩
            · obtain ⟨_, _, _, q', a1, a2, b1, b2⟩ := ah.mp h0
              rw [← aF g₀.cut_strictMono (hr u) ⟨a1, a2⟩,
                ← aF g₀.cut_strictMono (hr v) ⟨b1, b2⟩] at q'; exact lt_asymm q q'
            · exact h.ne ((aF g₀.cut_strictMono (hr u) ⟨t1, lt_trans l t2⟩).trans
                (aF g₀.cut_strictMono ⟨t1.trans l.le, t2⟩ (hr v)))) h1 h2 q1 q2 l1 l2 m1
      have jQ : ∀ {r1 r2 : Fin g₀.arity → Fin n}, (∀ w, aJ g₀.cut w (r1 w).1) →
          (∀ w, aJ g₀.cut w (r2 w).1) → ∀ z, (∀ w ≠ z, r1 w = r2 w) → ∀ {x y}, x < y →
            g₀.quot y < g₀.quot x → ∀ l1 l2, mkPosPair (r1 x) (r1 y) l1 ∈ G →
              mkPosPair (r2 x) (r2 y) l2 ∈ G := fun {_ _} hr1 hr2 z eq {_ _} l q l1 l2 m => by
        obtain ⟨u, v, lv, qv, uz, vz⟩ := gS jR g₀.quot_simple z
        have a := (hr1 u).2.trans_le ((aR g₀ lv).trans (hr1 v).1)
        have b := (hr2 u).2.trans_le ((aR g₀ lv).trans (hr2 v).1)
        have e : mkPosPair _ _ a = mkPosPair _ _ b := SX (PX (eq u uz) (eq v vz))
        exact jf hr2 lv l qv q b l2 (e ▸ jf hr1 l lv q qv l1 a m)
      have sh : ∀ {x y} (l : x < y), g₀.quot y < g₀.quot x → ∀ {a b c d : Fin n},
          aJ g₀.cut x a.1 → aJ g₀.cut y b.1 → aJ g₀.cut x c.1 → aJ g₀.cut y d.1 →
          ∀ l1 l2, mkPosPair a b l1 ∈ G → mkPosPair c d l2 ∈ G :=
        fun {x y} l q {a b c d} ha hb hc hd _ _ m => by
          let R u v w := if w = x then u else if w = y then v else bH g₀ w
          have hR : ∀ {u v}, aJ g₀.cut x u.1 → aJ g₀.cut y v.1 →
              ∀ w, aJ g₀.cut w (R u v w).1 := fun hu hv w => by
            dsimp only [R]; split_ifs with e1 e2; exacts [e1 ▸ hu, e2 ▸ hv, af g₀ w]
          have ep : ∀ u v (lu : u < v) (lr : R u v x < R u v y),
              mkPosPair (R u v x) (R u v y) lr = mkPosPair u v lu := fun _ _ _ _ =>
            SX (PX (if_pos rfl) (by simp [R, l.ne']))
          have lA : R a b x < R a b y := by simpa [R, l.ne'] using ‹a < b›
          have lM : R c b x < R c b y := by
            simpa [R, l.ne'] using hc.2.trans_le ((aR g₀ l).trans hb.1)
          have lC : R c d x < R c d y := by simpa [R, l.ne'] using ‹c < d›
          rw [← ep c d _ lC]; exact jQ (hR hc hb) (hR hc hd) y (fun _ h => by simp [R, h])
            l q lM lC (jQ (hR ha hb) (hR hc hb) x (fun _ h => by simp [R, h]) l q lA lM
              ((ep a b _ lA).symm ▸ m))
      obtain ⟨p₀, mG, m0⟩ := not_disjoint_iff.mp dj; obtain ⟨_, _, l0, q0, a0, b0⟩ := bb.mp m0
      refine CanonDiamond.eq (gk c0 cr hi sub ga gb fun p hp => ?_)
      obtain ⟨_, _, l1, q1, c1, d1⟩ := bb.mp hp
      exact sh l1 q1 (af g₀ _) (af g₀ _) c1 d1 (cU g₀ l1) p.2
        (jf (af g₀) l0 l1 q0 q1 (cU g₀ l0) (cU g₀ l1)
          (sh l0 q0 a0 b0 (af g₀ _) (af g₀ _) p₀.2 (cU g₀ l0) mG))⟩

theorem isIndecompPerm_iff_existsUnique_genIndex {n : ℕ} (π : Perm (Fin n)) :
    IsIndecompPerm π ↔ ∃! g : GenIndex n, permInvSet π = genInvSet g :=
  have q : ∀ {u : Perm (Fin n)}, permInvSet u = ∅ → u = 1 := fun h => ak n (h.trans (aq n).symm)
  have d : ∀ g : yX n, ∀ {u}, permInvSet u = genInvSet g → u ≠ 1 := fun g {_} h e =>
    (aD g).ne_empty (h.symm.trans (e ▸ aq n))
  (by
  refine ⟨fun ⟨k, b⟩ => ?_, fun ⟨g, hg, _⟩ => ⟨d g hg, fun u v dj un => (dm g (a6 u) (a6 v) dj
      (un.trans hg)).imp q q⟩⟩
  obtain ⟨g₀, a, c, _⟩ := cE k; obtain ⟨v, p, _⟩ := (zP _).mp c; have hg := a4 g₀
  have j := (b (genPerm g₀) v (hg.symm ▸ p.symm ▸ disjoint_sdiff)
    (hg.symm ▸ p.symm ▸ US a)).resolve_left (d g₀ hg)
  have f := Subset.antisymm
    (sdiff_eq_empty_iff_subset.mp (p.symm.trans (j ▸ aq n))) a
  exact ⟨g₀, f, fun _ h => cA n (h.symm.trans f)⟩)
end
section TypeAPresentation
open Finset Submodule
def gcommRel (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) :
    FreeAlgebra K ι → FreeAlgebra K ι → Prop := fun a b =>
  (∃ i j : ι, a = FreeAlgebra.ι K i * FreeAlgebra.ι K j ∧
    b = ((-1 : K) ^ (deg i * deg j)) • (FreeAlgebra.ι K j * FreeAlgebra.ι K i)) ∨
  (∃ i : ι, Odd (deg i) ∧ a = FreeAlgebra.ι K i * FreeAlgebra.ι K i ∧ b = 0)
def FreeGradedCommAlgebra (K : Type u) [Field K] (ι : Type*) (deg : ι → ℕ) :=
  RingQuot (gcommRel K deg)
instance instRingFGC (K : Type u) [Field K] (ι : Type*) (deg : ι → ℕ) :
    Ring (FreeGradedCommAlgebra K ι deg) := inferInstanceAs (Ring (RingQuot (gcommRel K deg)))
instance instAlgebraFGC (K : Type u) [Field K] (ι : Type*) (deg : ι → ℕ) :
    Algebra K (FreeGradedCommAlgebra K ι deg) :=
  inferInstanceAs (Algebra K (RingQuot (gcommRel K deg)))
private abbrev zG := @FreeGradedCommAlgebra
def fgcGen (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (i : ι) :
    FreeGradedCommAlgebra K ι deg := mkAlgHom K (gcommRel K deg) (FreeAlgebra.ι K i)
private abbrev zF := @fgcGen
def fgcDeg (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (p : ℕ) :
    Submodule K (FreeGradedCommAlgebra K ι deg) :=
  span K {x | ∃ l : List ι, (l.map deg).sum = p ∧ x = (l.map (fgcGen K deg)).prod}
def fgcWord (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (k : ℕ) :
    Submodule K (FreeGradedCommAlgebra K ι deg) :=
  span K {x | ∃ l : List ι, l.length = k ∧ x = (l.map (fgcGen K deg)).prod}
def fgcAugIdeal (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) :
    Ideal (FreeGradedCommAlgebra K ι deg) := Ideal.span (Set.range (fgcGen K deg))
private lemma dV {K : Type u} [Field K] {ι : Type*} (deg : ι → ℕ) (i j : ι) :
  fgcGen K deg i * fgcGen K deg j =
    ((-1 : K) ^ (deg i * deg j)) • (fgcGen K deg j * fgcGen K deg i) :=
  let m := mkAlgHom K (gcommRel K deg)
  (m.map_mul _ _).symm.trans ((mkAlgHom_rel (s := gcommRel K deg) K (inl ⟨i, j, rfl, rfl⟩)).trans
    ((map_smul m _ _).trans (congrArg _ (m.map_mul _ _))))
private lemma en {K : Type u} [Field K] {ι : Type*} (deg : ι → ℕ) (i : ι)
  (a : Odd (deg i)) : fgcGen K deg i * fgcGen K deg i = 0 :=
  ((mkAlgHom K (gcommRel K deg)).map_mul _ _).symm.trans
    ((mkAlgHom_rel (s := gcommRel K deg) K (inr ⟨i, a, rfl, rfl⟩)).trans
      (mkAlgHom K (gcommRel K deg)).map_zero)
lemma gy {K : Type u} [Field K] {ι : Type*} (deg : ι → ℕ) {A : Type*} [Ring A]
    [Algebra K A] (f : ι → A) (hc : ∀ i j, f i * f j = ((-1 : K) ^ (deg i * deg j)) • (f j * f i))
    (c : ∀ i, Odd (deg i) → f i * f i = 0) {a b} (h : gcommRel K deg a b) :
    FreeAlgebra.lift K f a = FreeAlgebra.lift K f b := by
  rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, h, rfl, rfl⟩
  · simp [hc i j]
  · simp [c i h]
noncomputable def fgcLift {K : Type u} [Field K] {ι : Type*} (deg : ι → ℕ) {A : Type*} [Ring A]
    [Algebra K A] (f : ι → A)
    (hcomm : ∀ i j, f i * f j = ((-1 : K) ^ (deg i * deg j)) • (f j * f i))
    (hodd : ∀ i, Odd (deg i) → f i * f i = 0) : FreeGradedCommAlgebra K ι deg →ₐ[K] A :=
  liftAlgHom K ⟨FreeAlgebra.lift K f, fun {_ _} => gy deg f hcomm hodd⟩
section FgcMore
variable {K : Type u} [Field K] {ι : Type*} {deg : ι → ℕ}
private lemma dW (deg : ι → ℕ) {A : Type*} [Ring A] [Algebra K A] (f : ι → A)
  (hc : ∀ i j, f i * f j = ((-1 : K) ^ (deg i * deg j)) • (f j * f i))
  (ho : ∀ i, Odd (deg i) → f i * f i = 0) (i : ι) : fgcLift deg f hc ho (fgcGen K deg i) = f i :=
  (RL _ _ _ _).trans (FreeAlgebra.lift_ι_apply f i)
private lemma eK {P : zG K ι deg → Prop}
  (d : ∀ c, P (algebraMap K (zG K ι deg) c)) (hG : ∀ i, P (fgcGen K deg i))
  (e : ∀ a b, P a → P b → P (a * b)) (f : ∀ a b, P a → P b → P (a + b))
  (x : zG K ι deg) : P x := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective K (gcommRel K deg) x
  exact FreeAlgebra.induction K ι (fun c => by rw [AlgHom.commutes]; exact d c) hG
    (fun _ _ a b => by rw [ML]; exact e _ _ a b)
    (fun _ _ a b => by rw [MD]; exact f _ _ a b) w
private lemma eM {P Q R : List ι → Prop} (h : ∀ a b, P a → Q b → R (a ++ b))
  {u v : zG K ι deg}
  (hu : u ∈ span K {x | ∃ l, P l ∧ x = (l.map (fgcGen K deg)).prod})
  (hv : v ∈ span K {x | ∃ l, Q l ∧ x = (l.map (fgcGen K deg)).prod}) :
  u * v ∈ span K {x | ∃ l, R l ∧ x = (l.map (fgcGen K deg)).prod} := by
  refine span_induction ?_ (by simp) (fun _ _ _ _ x y => by rw [add_mul]; exact add_mem x y)
    (fun c _ _ x => by rw [smul_mul_assoc]; exact smul_mem _ c x) hu
  rintro _ ⟨a, d, rfl⟩; refine span_induction ?_ (by simp)
    (fun _ _ _ _ x y => by rw [mul_add]; exact add_mem x y)
    (fun c _ _ x => by rw [mul_smul_comm]; exact smul_mem _ c x) hv
  rintro _ ⟨b, e, rfl⟩; exact subset_span ⟨a ++ b, h a b d e, by simp⟩
private lemma gn (deg : ι → ℕ) {R : Set (zG K ι deg)}
  (f : ∀ r ∈ R, ∃ p, r ∈ fgcDeg K deg p) : (Ideal.span R).IsTwoSided :=
  have e {p x} (hx : x ∈ fgcDeg K deg p) (j) :
      x * zF K deg j = ((-1 : K) ^ (p * deg j)) • (zF K deg j * x) := by
    refine span_induction ?_ (by simp) (fun _ _ _ _ a b => by rw [add_mul, a, b, mul_add, smul_add])
      (fun _ _ _ a => by rw [smul_mul_assoc, a, mul_smul_comm, smul_comm]) hx
    clear hx; rintro _ ⟨l, rfl, rfl⟩; induction l with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, add_mul]
      rw [MA, ih, mul_smul_comm, ← MA, dV deg i j,
        smul_mul_assoc, SM, ← pow_add, add_comm _ (deg i * deg j), MA]
  ⟨fun {a} b => eK (P := fun z => ∀ x ∈ Ideal.span R, x * z ∈ Ideal.span R)
    (fun _ _ x => by rw [← Algebra.commutes]; exact Ideal.mul_mem_left _ _ x)
    (fun j _ => span_induction (fun r d => let ⟨_, p⟩ := f r d; by
        rw [e p j, Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span d))) (by simp)
      (fun _ _ _ _ u v => by rw [add_mul]; exact add_mem u v)
      fun c _ _ u => by rw [smul_mul_assoc]; exact smul_mem _ c u)
    (fun _ _ u v _ x => by rw [← MA]; exact v _ (u _ x))
    (fun _ _ u v _ x => by rw [mul_add]; exact add_mem (u _ x) (v _ x)) b a⟩
end FgcMore
def blockChainStep {n : ℕ} (g : GenIndex n) (t : Fin (g.arity - 1)) : GenIndex n :=
  have h : t.1 + 1 < g.arity := Nat.add_lt_of_lt_sub t.2
  blockGen (g.cut ⟨t.1, Nat.lt_trans (lt_succ_self _) (Nat.lt_succ_of_lt h)⟩)
    (g.cut ⟨t.1 + 1, Nat.lt_succ_of_lt h⟩) (g.cut (last g.arity))
    (g.cut_strictMono (mk_lt_mk.mpr (lt_succ_self t.1)))
    (g.cut_strictMono (mk_lt_mk.mpr h))
private abbrev zQ := @blockChainStep
def blockChainProd (K : Type u) [Field K] {n : ℕ} (g : GenIndex n) :
    FreeGradedCommAlgebra K (GenIndex n) genDeg :=
  ((finRange (g.arity - 1)).map fun t => fgcGen K genDeg (blockChainStep g t)).prod
def r3Sign {n : ℕ} (g : GenIndex n) : ℤ := shuffleSign (genInvSet g) (genInvSet (genRev g))
def relR1 (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ g₁ g₂ : GenIndex n, (g₁ < g₂ ∨ (g₁ = g₂ ∧ Even (genDeg g₁))) ∧
    ¬ (Disjoint (genInvSet g₁) (genInvSet g₂) ∧ IsPairBiconvex (genInvSet g₁ ∪ genInvSet g₂)) ∧
    x = fgcGen K genDeg g₁ * fgcGen K genDeg g₂}
def relR2 (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ (c₀ c₁ c₂ c₃ : Fin (n + 1)) (h01 : c₀ < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃),
    x = fgcGen K genDeg (blockGen c₀ c₁ c₂ h01 h12) *
          fgcGen K genDeg (blockGen c₀ c₂ c₃ (lt_trans h01 h12) h23) -
        ((-1 : K) ^ ((c₁.1 - c₀.1).choose 2 * (c₂.1 - c₁.1) * (c₃.1 - c₂.1))) •
          (fgcGen K genDeg (blockGen c₀ c₁ c₃ h01 (lt_trans h12 h23)) *
            fgcGen K genDeg (blockGen c₁ c₂ c₃ h12 h23))}
def relR3 (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ g : GenIndex n, 4 ≤ g.arity ∧ g < genRev g ∧
    x = fgcGen K genDeg g * fgcGen K genDeg (genRev g) - (r3Sign g : K) • blockChainProd K g}
def DefiningRel (K : Type u) [Field K] (n : ℕ) :
    Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) := relR1 K n ∪ relR2 K n ∪ relR3 K n
def relIdeal (K : Type u) [Field K] (n : ℕ) :
    Ideal (FreeGradedCommAlgebra K (GenIndex n) genDeg) := Ideal.span (DefiningRel K n)
private lemma eZ {n a b c d : ℕ} (e : b ≤ c) (hd : d ≤ n) :
  #{p : yV n | a ≤ p.1.1.1 ∧ p.1.1.1 < b ∧ c ≤ p.1.2.1 ∧ p.1.2.1 < d} = (b - a) * (d - c) := by
  rw [← Nat.card_Ico a b, ← Nat.card_Ico c d, ← card_product]
  refine card_bij (fun p _ => (p.1.1.1, p.1.2.1))
    (fun _ h => by simp only [mem_filter, MU, true_and, mem_product, mem_Ico] at h ⊢; tauto)
    (fun _ _ _ _ h => SX (PX (FX (Prod.mk.inj h).1) (FX (Prod.mk.inj h).2)))
    fun ⟨x, y⟩ h => by rw [mem_product, mem_Ico, mem_Ico] at h; exact
      ⟨mkPosPair ⟨x, by omega⟩ ⟨y, by omega⟩ (mk_lt_mk.mpr (by omega)), by simp [aY, h], rfl⟩
private lemma d6 {n : ℕ} (a b c : Fin (n + 1)) (h1 : a < b) (h2 : b < c) :
  genDeg (blockGen a b c h1 h2) = (b.1 - a.1) * (c.1 - b.1) := by
  rw [genDeg, ← eZ (n := n) le_rfl (Nat.le_of_lt_succ c.2)]; congr 1; ext; simp [a7]
private lemma fH {n : ℕ} (a b : ℕ) (hb : b ≤ n) :
  #{p : yV n | a ≤ p.1.1.1 ∧ p.1.2.1 < b} = (b - a).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [show b + 1 - a = b - a + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
        ← ih (Nat.le_of_succ_le hb), show b - a = (b - a) * (b + 1 - b) by simp,
        ← eZ (n := n) le_rfl hb, ← CU (disjoint_filter.mpr
          (by intros; omega))]; congr 1; ext p; have : p.1.1.1 < p.1.2.1 := p.2; simp; omega
    · rw [Nat.sub_eq_zero_of_le (by omega), show Nat.choose 0 2 = 0 from rfl, card_eq_zero,
        filter_eq_empty_iff]; intro p _; have : p.1.1.1 < p.1.2.1 := p.2; omega
private def cx {n m : ℕ} (c : Fin (m + 1) → Fin (n + 1)) (lo hi : ℕ) : Finset (yV n) :=
  {p | ∃ u : Fin m, lo ≤ u.1 ∧ u.1 < hi ∧ (c u.castSucc).1 ≤ p.1.1.1 ∧ p.1.1.1 < (c u.succ).1 ∧
    (c u.succ).1 ≤ p.1.2.1 ∧ p.1.2.1 < (c (last m)).1}
private lemma dk {n m : ℕ} (c : Fin (m + 1) → Fin (n + 1)) (lo hi : ℕ) :
  zK (cx c lo hi) :=
  ⟨fun _ _ _ _ b u v => let ⟨t, x, y, a1, a2, b1, _⟩ := (mem_filter.mp u).2
    mem_filter.mpr ⟨MU _, t, x, y, a1, a2, ET b1 (zJ.mp b).le,
      (mem_filter.mp v).2.choose_spec.2.2.2.2.2⟩,
   fun _ j _ a b h => let ⟨u, x, y, u1, u2, l1, l2⟩ := (mem_filter.mp h).2
    if hj : (c u.succ).1 ≤ j.1
    then inl (mem_filter.mpr ⟨MU _, u, x, y, u1, u2, hj, lt_trans (zJ.mp b) l2⟩)
    else inr (mem_filter.mpr ⟨MU _, u, x, y, ET u1 (zJ.mp a).le, not_le.mp hj, l1, l2⟩)⟩
private lemma cM {n : ℕ} (g : yX n) (lo hi : ℕ) : cx g.cut lo hi =
  (univ.filter fun t : Fin (g.arity - 1) => lo ≤ t.1 ∧ t.1 < hi).biUnion
    fun t => genInvSet (zQ g t) := ext fun _ => by
  simp only [cx, mem_filter, mem_biUnion, blockChainStep, a7, MU, true_and]
  exact ⟨fun ⟨u, x, y, a1, a2, b1, b2⟩ => ⟨⟨u.1, Nat.lt_sub_of_add_lt (zJ.mp
    ((yC g).lt_iff_lt.mp (zJ.mpr (TR b1 b2))))⟩, ⟨x, y⟩, a1, a2, b1, b2⟩,
    fun ⟨t, ⟨x, y⟩, h⟩ => ⟨⟨t.1, by omega⟩, x, y, h⟩⟩
private lemma cB {n : ℕ} (g : yX n) (hr : 4 ≤ g.arity) :
  Disjoint (genInvSet g) (genInvSet (genRev g)) ∧
  genInvSet g ∪ genInvSet (genRev g) = cx g.cut 0 g.arity ∧
  univ.biUnion (fun t => genInvSet (zQ g t)) = cx g.cut 0 g.arity ∧
  ∀ t s, t < s → ∀ p ∈ genInvSet (zQ g t), ∀ q ∈ genInvSet (zQ g s), p < q :=
  have j (u v : Fin g.arity) : (genRev g).quot v < (genRev g).quot u ↔ g.quot u < g.quot v := by
    rw [show (genRev g).quot = permRev g.quot from if_pos hr]
    change g.arity - 1 - (g.quot v).1 < g.arity - 1 - (g.quot u).1 ↔ (g.quot u).1 < (g.quot v).1
    have := (g.quot u).2; have := (g.quot v).2; omega
  (by
  refine ⟨DL.mpr fun _ a b => ?_, ext fun p => ?_,
    by rw [cM]; ext; simp only [mem_biUnion, mem_filter, MU, Nat.zero_le, true_and]
       exact exists_congr fun t => (and_iff_right (by omega)).symm, fun t s h _ p _ q => ?_⟩
  · obtain ⟨u, v, _, q1, a1, a2, b1, b2⟩ := ah.mp a
    obtain ⟨_, _, _, q2, c1, c2, d1, d2⟩ := ah.mp b; cases aU g a1 a2 c1 c2; cases aU g b1 b2 d1 d2
    exact lt_asymm q1 ((j u v).mp q2)
  · simp only [cx, mem_union, ah, mem_filter, MU, Nat.zero_le, Fin.is_lt, true_and]
    refine ⟨?_, fun ⟨u, a1, a2, b1, b2⟩ => ?_⟩
    · rintro (⟨u, v, h, _, a, b, c, d⟩ | ⟨u, v, h, _, a, b, c, d⟩) <;> exact ⟨u, a, b,
        ET (aR g h) c, lt_of_lt_of_le d ((yC g).monotone (Fin.le_last _))⟩
    · obtain ⟨v, v1, v2⟩ := aE g
        (ET ((yC g).monotone (Fin.zero_le _)) b1) b2
      have f := lt_of_le_of_ne (eh g a1 a2 v1 v2 p.2.le) fun e => b1.not_gt (e ▸ v2)
      exact (LG (g.quot.injective.ne f.ne)).elim
        (fun h => inr ⟨u, v, f, (j u v).mpr h, a1, a2, v1, v2⟩)
        fun h => inl ⟨u, v, f, h, a1, a2, v1, v2⟩
  · simp only [blockChainStep, a7] at p q
    exact Prod.Lex.lt_iff.mpr (inl (zJ.mpr (lt_of_lt_of_le p.2.1
      (ET ((yC g).monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt h))) q.1)))))
private lemma eN (K : Type u) [Field K] (n : ℕ) :
  ∀ r ∈ DefiningRel K n, ∃ p, r ∈ fgcDeg K (@genDeg n) p :=
  have q (a b) : zF K genDeg a * zF K genDeg b ∈ fgcDeg K (@genDeg n) (genDeg a +
    genDeg b) := subset_span ⟨[a, b], by simp, by simp⟩
  (by
  rintro _ ((⟨a, b, _, _, rfl⟩ | ⟨a, b, c, d, j, f, k, rfl⟩) | ⟨g, z, _, rfl⟩)
  · exact ⟨_, q a b⟩
  · have e : genDeg (blockGen a b c j f) + genDeg (blockGen a c d (lt_trans j f) k) =
        genDeg (blockGen a b d j (lt_trans f k)) + genDeg (blockGen b c d f k) := by
      simp only [d6]; zify [show a.1 ≤ b.1 from j.le, show b.1 ≤ c.1 from f.le,
        show c.1 ≤ d.1 from k.le, show a.1 ≤ c.1 from (lt_trans j f).le,
        show b.1 ≤ d.1 from (lt_trans f k).le]; ring
    exact ⟨_, sub_mem (q _ _) (smul_mem _ _ (e ▸ q _ _))⟩
  · obtain ⟨hd, hu, w, y⟩ := cB g z
    have x := congrArg card (hu.trans w.symm)
    rw [CU hd, card_biUnion fun s _ t _ ne => DL.mpr fun p a b =>
      (LG ne).elim (fun h => (y s t h p a p b).false)
        fun h => (y t s h p b p a).false, Fin.sum_univ_def] at x
    exact ⟨_, sub_mem (q _ _) <| smul_mem _ _ <| z8 ⟨(finRange _).map
      (blockChainStep g), by simpa [List.map_map, Function.comp_def, genDeg] using x.symm,
      by simp [blockChainProd, List.map_map, Function.comp_def]⟩⟩)
instance instIsTwoSidedRelIdeal (K : Type u) [Field K] (n : ℕ) : (relIdeal K n).IsTwoSided :=
  gn (@genDeg n) (eN K n)
def PresentedAlgebra (K : Type u) [Field K] (n : ℕ) :=
  FreeGradedCommAlgebra K (GenIndex n) genDeg ⧸ relIdeal K n
instance instRingPres (K : Type u) [Field K] (n : ℕ) : Ring (PresentedAlgebra K n) :=
  Ideal.Quotient.ring _
instance instAlgebraPres (K : Type u) [Field K] (n : ℕ) : Algebra K (PresentedAlgebra K n) :=
  Ideal.Quotient.algebra K
instance instModulePres (K : Type u) [Field K] (n : ℕ) : Module K (PresentedAlgebra K n) :=
  Algebra.toModule
private abbrev yP := @PresentedAlgebra
private def pQ (K : Type u) [Field K] (n : ℕ) :
    zG K (yX n) genDeg →ₐ[K] yP K n := mkₐ K (relIdeal K n)
def presGen (K : Type u) [Field K] {n : ℕ} (g : GenIndex n) : PresentedAlgebra K n :=
  mkₐ K (relIdeal K n) (fgcGen K genDeg g)
def presentedDeg (K : Type u) [Field K] (n p : ℕ) : Submodule K (PresentedAlgebra K n) :=
  map (mkₐ K (relIdeal K n)).toLinearMap (fgcDeg K (@genDeg n) p)
section PresProofs
variable {K : Type u} [Field K] {n : ℕ}
private lemma bq {S : Finset (yV n)} (h : zK S) : ∃ π, permInvSet π = S :=
  let ⟨π, hπ, _⟩ := (zP S).mp h; ⟨π, hπ⟩
private lemma h7 {ι : Type*} [LinearOrder ι] {A B : Finset ι} (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
  shuffleSign A B = 1 := by
  rw [shuffleSign, shuffleInv, card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ p =>
    (h _ (mem_product.mp p).1 _ (mem_product.mp p).2).not_gt), pow_zero]
private lemma fs (a b c d : Fin (n + 1)) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    let b1 := genInvSet (blockGen a b c h1 h2)
    let b2 := genInvSet (blockGen a c d (lt_trans h1 h2) h3)
    let b3 := genInvSet (blockGen a b d h1 (lt_trans h2 h3))
    let b4 := genInvSet (blockGen b c d h2 h3)
    Disjoint b1 b2 ∧ Disjoint b3 b4 ∧ b1 ∪ b2 = b3 ∪ b4 ∧ zK (b3 ∪ b4) ∧
    shuffleSign b3 b4 = 1 ∧
    shuffleSign b1 b2 = (-1 : ℤ) ^ ((b.1 - a.1).choose 2 * (c.1 - b.1) * (d.1 - c.1)) :=
  have : a.1 < b.1 := h1; have : b.1 < c.1 := h2; have : c.1 < d.1 := h3; have := d.2
  have g {p q : yV n} (hp : p.1.2.1 < c.1) (hq : c.1 ≤ q.1.2.1) (h : q < p) : q.1.1 < p.1.1 :=
    (Prod.Lex.lt_iff.mp h).resolve_right fun ⟨_, l⟩ => hq.not_gt (lt_trans l hp)
  (by
  refine ⟨DL.mpr fun _ p q => by rw [a7] at p q; omega,
    DL.mpr fun _ p q => by rw [a7] at p q; omega,
    by ext; simp only [mem_union, a7]; omega,
    ⟨fun _ _ _ u v p q => by simp only [mem_union, a7, aY] at p q ⊢
                             have := zJ.mp u; have := zJ.mp v; omega,
     fun _ _ _ u v p => by simp only [mem_union, a7, aY] at p ⊢
                           have := zJ.mp u; have := zJ.mp v; omega⟩,
    h7 (fun _ p _ q => by
      rw [a7] at p q; exact show (_ : Fin n ×ₗ Fin n) < _ from
        Prod.Lex.lt_iff.mpr (inl (zJ.mpr (lt_of_lt_of_le p.2.1 q.1)))),
    congrArg ((-1 : ℤ) ^ ·) ?_⟩
  change #{x ∈ genInvSet _ ×ˢ genInvSet _ | x.2 < x.1} = _
  rw [← fH (n := n) a.1 b.1 (by omega), ← Nat.card_Ico b.1 c.1, ← Nat.card_Ico c.1 d.1,
    ← card_product, ← card_product]
  refine card_bij (fun x h => ((mkPosPair x.2.1.1 x.1.1.1 (by
      obtain ⟨m, l⟩ := z1.mp h; obtain ⟨p, q⟩ := mem_product.mp m
      rw [a7] at p q; exact g p.2.2.2 q.2.2.1 l), x.1.1.2.1), x.2.1.2.1))
    (fun _ h => by obtain ⟨m, l⟩ := z1.mp h; obtain ⟨p, q⟩ := mem_product.mp m
                   rw [a7] at p q; have := Fin.lt_def.mp (g p.2.2.2 q.2.2.1 l)
                   simp only [mem_product, mem_filter, MU, true_and, mem_Ico, aY]; omega)
    (fun _ _ _ _ h => by
      obtain ⟨f, h3⟩ := Prod.mk.inj h; obtain ⟨e, h2⟩ := Prod.mk.inj f
      obtain ⟨e1, e2⟩ := Prod.mk.inj (congrArg Subtype.val e); exact PX (SX (PX e2 (FX h2)))
        (SX (PX e1 (FX h3))))
    fun ⟨⟨r, y⟩, z⟩ h => by
      simp only [mem_product, mem_filter, MU, true_and, mem_Ico] at h
      have : r.1.1.1 < r.1.2.1 := r.2; have := r.1.2.2
      exact ⟨(mkPosPair r.1.2 ⟨y, by omega⟩ (zJ.mpr (by change r.1.2.1 < y; omega)),
        mkPosPair r.1.1 ⟨z, by omega⟩ (zJ.mpr (by change r.1.1.1 < z; omega))),
        z1.mpr ⟨mem_product.mpr ⟨by rw [a7]; dsimp [mkPosPair]; omega,
          by rw [a7]; dsimp [mkPosPair]; omega⟩, Prod.Lex.lt_iff.mpr (inl r.2)⟩,
        by ext <;> rfl⟩)
private lemma f5 {A : Type*} [Monoid A] {m k : ℕ} (f : Fin m → A) (h : k < m) :
  (((finRange m).drop k).map f).prod = f ⟨k, h⟩ * (((finRange m).drop (k + 1)).map f).prod :=
  by rw [← List.getElem_cons_drop (by simp [h]), List.getElem_finRange, List.map_cons,
       List.prod_cons]; rfl
private lemma fJ (g : yX n) (hr : 4 ≤ g.arity) (π : Perm (Fin n))
  (hπ : permInvSet π = genInvSet g ∪ genInvSet (genRev g)) :
  ((finRange (g.arity - 1)).map fun t => permBasis K (genPerm (zQ g t))).prod =
    permBasis K π :=
  have ⟨_, f, _, w⟩ := cB g hr
  have j (k) (hk : k ≤ g.arity - 1) : ∃ σ, permInvSet σ = cx g.cut k g.arity ∧
      (((finRange (g.arity - 1)).drop k).map
        fun t => zB K (genPerm (zQ g t))).prod = zB K σ := by
    induction hd : g.arity - 1 - k generalizing k with
    | zero => obtain rfl : k = g.arity - 1 := by omega
              exact ⟨1, by rw [aq, cM]; ext; simp; omega,
                by rw [List.drop_eq_nil_of_le (by simp)]; rfl⟩
    | succ _ ih =>
      have d : k < g.arity - 1 := by omega
      obtain ⟨σ, hσ, r⟩ := ih (k + 1) (by omega) (by omega)
      obtain ⟨τ, hτ⟩ := bq (dk g.cut k g.arity)
      have c : ∀ p ∈ genInvSet (zQ g ⟨k, d⟩), ∀ q ∈ permInvSet σ, p < q := fun p a q b => by
        rw [hσ, cM] at b; obtain ⟨s, j, b⟩ := mem_biUnion.mp b
        exact w _ s (mk_lt_mk.mpr (z1.mp j).2.1) p a q b
      refine ⟨τ, hτ, ?_⟩
      rw [f5 _ d, r, permBasis_mul_eq _ _ τ (a4 (blockChainStep g ⟨k, d⟩) ▸
        DL.mpr fun p a b => (c p a p b).false) (by
          rw [a4, hσ, hτ, cM, cM]; ext; simp only [mem_union, mem_biUnion, mem_filter, MU, true_and]
          exact ⟨fun h => h.elim (⟨⟨k, d⟩, ⟨le_rfl, by omega⟩, ·⟩)
              fun ⟨s, h, m⟩ => ⟨s, ⟨by omega, h.2⟩, m⟩,
            fun ⟨s, h, m⟩ => if e : s.1 = k then inl ((FX e : s = ⟨k, d⟩) ▸ m)
              else inr ⟨s, ⟨by omega, h.2⟩, m⟩⟩),
        a4, h7 c, Int.cast_one, one_smul]
  (by
  obtain ⟨σ, hσ, r⟩ := j 0 (Nat.zero_le _); exact ak n (hσ.trans (f.symm.trans hπ.symm)) ▸ r)
private noncomputable def b6 (K : Type u) [Field K] (n : ℕ) :
    yP K n →ₐ[K] zI K n :=
  let ev := fgcLift (@genDeg n) (fun g => permBasis K (genPerm g))
    (fun a b => by
      by_cases c : Disjoint (permInvSet (genPerm a)) (permInvSet (genPerm b)) ∧
          ∃ π, permInvSet (genPerm a) ∪ permInvSet (genPerm b) = permInvSet π
      · obtain ⟨d, π, h⟩ := c
        have h' : permInvSet (genPerm b) ∪ permInvSet (genPerm a) = permInvSet π :=
          (union_comm _ _).trans h
        rw [permBasis_mul_eq (K := K) _ _ π d h, permBasis_mul_eq (K := K) _ _ π d.symm h',
          SM, cT d, a4 a, a4 b]; simp [Int.cast_mul, genDeg]
      · rw [permBasis_mul_eq_zero (K := K) _ _ c, permBasis_mul_eq_zero (K := K) _ _
          fun ⟨d, π, h⟩ => c ⟨d.symm, π, (union_comm _ _).trans h⟩, smul_zero])
    fun g _ => permBasis_mul_eq_zero _ _ fun ⟨d, _⟩ =>
      let ⟨_, h⟩ := aD g; disjoint_left.mp (a4 g ▸ d) h h
  have hg (g) : ev (fgcGen K genDeg g) = permBasis K (genPerm g) := dW (@genDeg n) _ _ _ g
  liftₐ (relIdeal K n) ev <| (Ideal.span_le (I := RingHom.ker ev.toRingHom)).mpr
    fun x hx => show ev x = 0 from by
      have pm (a b π) (d : Disjoint (genInvSet a) (genInvSet b))
          (u : genInvSet a ∪ genInvSet b = yU π) : ev (fgcGen K genDeg a) *
            ev (fgcGen K genDeg b) =
              (shuffleSign (genInvSet a) (genInvSet b) : K) • permBasis K π := by
        rw [hg, hg, permBasis_mul_eq _ _ π (by simpa [a4])
          (by simpa [a4]), a4, a4]
      rcases hx with (⟨_, _, _, f, rfl⟩ | ⟨a, b, c, d, j, k, p, rfl⟩) | ⟨g, e, _, rfl⟩
      · rw [ML, hg, hg]; refine permBasis_mul_eq_zero _ _ fun ⟨d, π, h⟩ => f ?_
        rw [a4, a4] at d h; exact ⟨d, h.symm ▸ a6 π⟩
      · obtain ⟨d1, d2, u, b, sr, sl⟩ := fs a b c d j k p; obtain ⟨π, hπ⟩ := bq b
        simp [pm _ _ π d1 (u.trans hπ.symm), pm _ _ π d2 hπ.symm, sl, sr]
      · obtain ⟨d, u, _⟩ := cB g e; obtain ⟨π, hπ⟩ := bq (dk g.cut 0 g.arity)
        rw [map_sub, ML, MS, pm _ _ π d (u.trans hπ.symm), blockChainProd, map_list_prod,
          List.map_map]
        simp only [Function.comp_def, hg, fJ g e π (hπ.trans u.symm), r3Sign, sub_self]
private lemma dc (g : yX n) :
  b6 K n (presGen K g) = permBasis K (genPerm g) := dW (@genDeg n) _ _ _ g
private lemma cQ (a b : yX n) :
  presGen K a * presGen K b = ((-1 : K) ^ (genDeg a * genDeg b)) • (presGen K b * presGen K a) :=
  by change pQ K n _ * pQ K n _ = _ • (pQ K n _ * pQ K n _); rw [← ML, ← ML, ← MS, dV]
private lemma c6 {r : ℕ} (σ : Perm (Fin r)) : permRev (permRev σ) = σ :=
  EX fun i => FX (Nat.sub_sub_self (Nat.le_sub_one_of_lt (σ i).2))
private lemma cw {g : yX n} (hr : 4 ≤ g.arity) : genRev (genRev g) = g :=
  cP rfl (fun _ => rfl) fun i => by
    have q1 : (genRev (genRev g)).quot = permRev (genRev g).quot := if_pos hr
    have q2 : (genRev g).quot = permRev g.quot := if_pos hr
    have h1 := congrArg (fun σ : Perm (Fin g.arity) => (σ i).1) q1
    have h2 := congrArg (fun σ : Perm (Fin g.arity) => (permRev σ i).1) q2
    exact (h1.trans h2).trans (congrArg (fun x : Fin g.arity => x.1)
      (DFunLike.congr_fun (c6 g.quot) i))
private lemma gC {ι : Type*} [LinearOrder ι] (A B : Finset ι) : (shuffleSign A B : K) ≠ 0 :=
  fun h => one_ne_zero (α := K) <| by
    rw [← Int.cast_one, ← au A B, CM, h, M1]
private lemma gD (g : yX n) (hr : 4 ≤ g.arity) :
  ∃ c : K, c ≠ 0 ∧ presGen K g * presGen K (genRev g) =
    c • ((finRange (g.arity - 1)).map fun t => presGen K (zQ g t)).prod := by
  have a {h : yX n} (h4 : 4 ≤ h.arity) (hl : h < genRev h) :
      presGen K h * presGen K (genRev h) = (r3Sign h : K) •
        ((finRange (h.arity - 1)).map fun t => presGen K (zQ h t)).prod := by
    have z : pQ K n
        (zF K genDeg h * zF K genDeg (genRev h) - (r3Sign h : K) • blockChainProd K h) =
        0 := (eq_zero_iff_mem (I := relIdeal K n)).mpr (zO (inr ⟨h, h4, hl, rfl⟩))
    simp only [map_sub, ML, MS, blockChainProd, map_list_prod, List.map_map] at z
    exact sub_eq_zero.mp z
  refine (LG fun e => (cB g hr).1.ne (aD g).ne_empty
    (congrArg genInvSet e)).elim (fun h => ⟨_, gC _ _, a hr h⟩) fun h => ?_
  have z := a (h := genRev g) hr ((cw hr).symm ▸ h); rw [cw hr] at z
  exact ⟨_, mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (gC _ _),
    by rw [cQ, z, SM]; rfl⟩
private noncomputable def bT {π : Perm (Fin n)} (hπ : π ≠ 1) :=
  let cd := cE hπ; (cd.choose, (bq cd.choose_spec.2.1).choose)
private lemma dq {π : Perm (Fin n)} (hπ : π ≠ 1) : genInvSet (bT hπ).1 ⊆ permInvSet π ∧
  permInvSet (bT hπ).2 = permInvSet π \ genInvSet (bT hπ).1 ∧
  #(permInvSet (bT hπ).2) < #(permInvSet π) ∧
  ∀ g, genInvSet g ⊆ permInvSet π → zK (permInvSet π \ genInvSet g) →
    CanonDiamond π (bT hπ).1 g := by
  let a := cE hπ; have b := (bq a.choose_spec.2.1).choose_spec; exact ⟨a.choose_spec.1, b, by
    have := (aD a.choose).card_pos; have := CL a.choose_spec.1
    dsimp [bT]; rw [b, card_sdiff_of_subset a.choose_spec.1]; omega, a.choose_spec.2.2⟩
private noncomputable def be (K : Type u) [Field K] {n : ℕ}
    (π : Perm (Fin n)) : yP K n :=
  if h : π = 1 then 1 else presGen K (bT h).1 * be K (bT h).2
termination_by #(yU π)
decreasing_by exact (dq h).2.2.1
private lemma dX (π : Perm (Fin n)) :
  ∃ ε : ℤ, ε * ε = 1 ∧ b6 K n (be K π) = (ε : K) • permBasis K π := by
  induction hm : #(yU π) using Nat.strongRecOn generalizing π with
  | ind _ ih =>
    by_cases h : π = 1
    · subst h; exact ⟨1, rfl, by rw [be, dif_pos rfl, map_one, Int.cast_one, one_smul]; rfl⟩
    · obtain ⟨b, a, c, _⟩ := dq h; obtain ⟨ε, hε, d⟩ := ih _ (hm ▸ c) _ rfl
      exact ⟨ε * shuffleSign (genInvSet (bT h).1) (yU (bT h).2),
        by rw [mul_mul_mul_comm, hε, au, M3], by
        rw [be, dif_neg h, ML, dc, d, mul_smul_comm, permBasis_mul_eq _ _ π
          (by rw [a4, a]; exact disjoint_sdiff_self_right)
          (by rw [a4, a, US b]), a4, SM, CM]⟩
private lemma es {m : ℕ} {c : Fin (m + 1) → Fin (n + 1)} (hc : StrictMono c)
  {T : Finset (yV n)} (hT : zK T) (k : ℕ)
  (jc : zK (T \ cx c 0 m)) : zK (T \ cx c 0 k) := by
  have sub {p} (h : p ∈ cx c 0 k) : p ∈ cx c 0 m :=
    let ⟨u, a, _, r⟩ := (z1.mp h).2; z1.mpr ⟨MU _, u, a, u.2, r⟩
  refine ⟨fun _ _ _ a b u v => zD.mpr ⟨hT.1 _ _ _ a b (zD.mp u).1 (zD.mp v).1,
    fun h => ((dk c 0 k).2 _ _ _ a b h).elim (zD.mp u).2 (zD.mp v).2⟩,
    fun i j l a b h => ?_⟩
  obtain ⟨t, nt⟩ := zD.mp h; have g : i.1 < j.1 := a; have z : j.1 < l.1 := b
  rcases hT.2 i j l a b t with x | x
  · refine if p : mkPosPair i j a ∈ cx c 0 k then inr ?_ else inl (zD.mpr ⟨x, p⟩)
    have d {y} (hy : y < l) : mkPosPair y l hy ∉ cx c 0 m := fun q =>
      let ⟨u, _, uk, u1, u2, j1, _⟩ := (z1.mp p).2
      nt (z1.mpr ⟨MU _, u, Nat.zero_le _, uk, u1, u2, ET j1 z.le,
        (z1.mp q).2.choose_spec.2.2.2.2.2⟩)
    exact zD.mpr ⟨(zD.mp ((jc.2 i j l a b (zD.mpr ⟨t, d _⟩)).resolve_left
      fun s => (zD.mp s).2 (sub p))).1, fun q => d _ (sub q)⟩
  · refine if p : mkPosPair j l b ∈ cx c 0 k then inl ?_ else inr (zD.mpr ⟨x, p⟩)
    have d {y} (hy : i < y) : mkPosPair i y hy ∉ cx c 0 m := fun q => by
      obtain ⟨u, _, uk, _, j2, l1, l2⟩ := (z1.mp p).2; obtain ⟨v, _, _, v1, _⟩ := (z1.mp q).2
      obtain ⟨s, f, hm⟩ := (univ.filter fun s : Fin (m + 1) => (c s).1 ≤ i.1).exists_max_image
        Fin.val
        ⟨0, z1.mpr ⟨MU _, ET (hc.monotone (Fin.zero_le v.castSucc)) v1⟩⟩
      have sl : s.1 < m := lt_of_le_of_ne (Nat.le_of_lt_succ s.2) fun e =>
        (lt_trans (lt_trans g z) l2).not_ge ((FX e : s = last m) ▸ (z1.mp f).2)
      let w : Fin m := ⟨s.1, sl⟩; have wu : w ≤ u := not_lt.mp fun h => by
        have hu : u.succ ≤ s := Fin.le_def.mpr (by
          change u.1 + 1 ≤ s.1; change u.1 < s.1 at h; omega)
        have h1 : (c u.succ).1 ≤ (c s).1 := Fin.le_def.mp (hc.monotone hu)
        have h2 : (c s).1 ≤ i.1 := (z1.mp f).2; change j.1 < _ at j2
        have : i.1 < j.1 := zJ.mp g; omega
      exact nt (z1.mpr ⟨MU _, w, Nat.zero_le _, TR wu uk,
        (z1.mp f).2, not_le.mp fun le => (lt_succ_self s.1).not_ge
          (hm w.succ (z1.mpr ⟨MU _, le⟩)),
        ET (hc.monotone (Fin.succ_le_succ_iff.mpr wu)) l1, l2⟩)
    exact zD.mpr ⟨(zD.mp ((jc.2 i j l a b (zD.mpr ⟨t, d _⟩)).resolve_right
      fun s => (zD.mp s).2 (sub p))).1, fun q => d _ (sub q)⟩
private lemma fK (g : yX n) (π : Perm (Fin n)) :
  (Disjoint (genInvSet g) (permInvSet π) → ∀ τ, genInvSet g ∪ permInvSet π = permInvSet τ →
    ∃ c : K, c ≠ 0 ∧ presGen K g * be K π = c • be K τ) ∧
  (¬ (Disjoint (genInvSet g) (permInvSet π) ∧ zK (genInvSet g ∪ permInvSet π)) →
    presGen K g * be K π = 0) :=
  let sEq (x y : yP K n) := ∃ c : K, c ≠ 0 ∧ x = c • y
  have pm (k) : (-1 : K) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
  have j {x y} {c : K} (hc : c ≠ 0) : sEq x y → sEq (c • x) y :=
    fun ⟨d, hd, h⟩ => ⟨c * d, mul_ne_zero hc hd, by rw [h, SM]⟩
  have f {u x y z} : sEq x y → sEq (u * y) z → sEq (u * x) z :=
    fun ⟨_, c, x⟩ h => by rw [x, mul_smul_comm]; exact j c h
  have jm {x y} : sEq x y → sEq y x :=
    fun ⟨c, hc, h⟩ => ⟨c⁻¹, inv_ne_zero hc, by rw [h, SM, inv_mul_cancel₀ hc, one_smul]⟩
  (by
  induction hM : #(genInvSet g) + #(permInvSet π) using Nat.strongRecOn generalizing g π with
  | ind M ih =>
    have ed {g' : yX n} {σ ρ} (hl : #(permInvSet ρ) < M) (hs : genInvSet g' ⊆ permInvSet ρ)
        (hσ : permInvSet σ = permInvSet ρ \ genInvSet g') :
        sEq (presGen K g' * be K σ) (be K ρ) :=
      have d : Disjoint (genInvSet g') (permInvSet σ) := hσ ▸ disjoint_sdiff_self_right
      have u : genInvSet g' ∪ permInvSet σ = permInvSet ρ := by rw [hσ, US hs]
      (ih _ (by rw [← CU d, u]; exact hl) g' σ rfl).1 d ρ u
    refine ⟨fun hd τ jf => ?_, fun jc => ?_⟩
    · have tM : #(permInvSet τ) = M := by rw [← jf, CU hd, hM]
      have jd {ρ A} (hρ : permInvSet ρ = permInvSet τ \ A) (ne : A.Nonempty)
          (hA : A ⊆ permInvSet τ) : #(permInvSet ρ) < M := by
        have := ne.card_pos; have := CL hA; rw [hρ, card_sdiff_of_subset hA, ← tM]; omega
      let rk (h : yX n) := if h.arity = 2 then n - (h.cut (last h.arity)).1 else n + 1
      induction hrk : rk g using Nat.strongRecOn generalizing g π with
      | ind _ ihr =>
        have hs : genInvSet g ⊆ permInvSet τ := jf ▸ subset_union_left
        have sd : permInvSet π = permInvSet τ \ genInvSet g := by
          rw [← jf, union_sdiff_cancel_left hd]
        have t1 : τ ≠ 1 := fun e => (aD g).ne_empty
          (subset_empty.mp (aq n ▸ e ▸ hs))
        obtain ⟨q₀, hπ₁, jj₁, dia⟩ := dq t1
        have je : sEq (presGen K (bT t1).1 * be K (bT t1).2) (be K τ) :=
          ⟨1, one_ne_zero, by conv_rhs => rw [be]; rw [dif_neg t1, one_smul]⟩
        have s (A B C : Finset (yV n)) : A \ (B ∪ C) = (A \ B) \ C := by ext; simp; tauto
        have sw {g' σ} (b : genInvSet g' ⊆ yU τ \ genInvSet g)
            (hσ : permInvSet σ = permInvSet τ \ (genInvSet g ∪ genInvSet g')) :
            sEq (be K π) (presGen K g' * be K σ) :=
          jm (ed (jd sd (aD g) hs) (sd ▸ b) (by rw [hσ, sd, s]))
        have jg (a b c d : Fin (n + 1)) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
            presGen K (blockGen a b c h1 h2) * presGen K (blockGen a c d (lt_trans h1 h2) h3) =
              ((-1 : K) ^ ((b.1 - a.1).choose 2 * (c.1 - b.1) * (d.1 - c.1))) •
                (presGen K (blockGen a b d h1 (lt_trans h2 h3)) * presGen K (blockGen b c d h2 h3))
                  :=
          sub_eq_zero.mp ((eq_zero_iff_mem (I := relIdeal K n)).mpr
            (zO (inl (inr ⟨a, b, c, d, h1, h2, h3, rfl⟩))))
        cases dia g hs (sd ▸ a6 π) with
        | eq e => rw [ak n (sd.trans (e ▸ hπ₁.symm)), e]; exact je
        | disj dg sb =>
          obtain ⟨σ, hσ⟩ := bq sb; refine f (sw (subset_sdiff.mpr ⟨q₀, dg.symm⟩) hσ) ?_
          rw [← MA, cQ, smul_mul_assoc, MA]
          exact j (pm _) (f (ed (tM ▸ jj₁) (hπ₁ ▸ subset_sdiff.mpr ⟨hs, dg⟩)
            (by rw [hσ, hπ₁, union_comm, s])) je)
        | r2Left a b c d h1 h2 h3 q h0e bs sb =>
          obtain ⟨_, d2, u2, _⟩ := fs a b c d h1 h2 h3; obtain ⟨σ, hσ⟩ := bq sb
          refine f (sw bs hσ) ?_; rw [← MA, cQ, smul_mul_assoc, q,
            jg a b c d h1 h2 h3, smul_mul_assoc, MA (presGen K _), ← h0e]
          exact j (pm _) (j (pm _) (f (u := presGen K (bT t1).1)
            (ed (tM ▸ jj₁) (hπ₁ ▸ subset_sdiff.mpr ⟨subset_union_right.trans
              (u2 ▸ union_subset (bs.trans sdiff_subset) (q ▸ hs)), h0e ▸ d2.symm⟩)
              (by rw [hσ, hπ₁, q, union_comm, u2, ← h0e, s])) je))
        | r2Right a b c d h1 h2 h3 q bs sb _ =>
          let b3 := blockGen a b d h1 (lt_trans h2 h3)
          obtain ⟨_, d2, u2, _⟩ := fs a b c d h1 h2 h3; obtain ⟨σ, hσ⟩ := bq sb
          have su := u2 ▸ union_subset (q ▸ hs) (bs.trans sdiff_subset)
          have c1 : cx ![a, b, c, d] 0 1 = genInvSet b3 := by ext; simp [cx, b3, a7]
          have c3 : cx ![a, b, c, d] 0 3 = genInvSet b3 ∪ genInvSet (blockGen b c d h2 h3) := by
            ext p; have : c.1 < d.1 := h3
            have : a.1 < b.1 := h1; have : b.1 < c.1 := h2; have : p.1.1.1 < p.1.2.1 := p.2
            simp only [cx, mem_filter, MU, true_and, mem_union, b3, a7]
            refine ⟨fun ⟨u, _, _, l1, l2, r1, r2⟩ => by
                fin_cases u <;> (dsimp [last] at l1 l2 r1 r2; omega),
              fun h => h.elim (fun h => ⟨0, by dsimp [last]; omega⟩) fun h =>
                if hc' : p.1.1.1 < c.1 then ⟨1, by dsimp [last]; omega⟩
                else ⟨2, by dsimp [last]; omega⟩⟩
          obtain ⟨ρ, hρ⟩ := bq (c1 ▸ es
            (Fin.strictMono_iff_lt_succ.mpr fun i : Fin 3 =>
              match i with | 0 => h1 | 1 => h2 | 2 => h3)
            (a6 τ) 1 (by rw [c3, ← u2, ← q, ← hσ]; exact a6 σ))
          refine f (sw bs hσ) ?_; rw [← MA, q, jg a b c d h1 h2 h3, smul_mul_assoc,
            MA (presGen K b3)]; have w := subset_union_left.trans su
          have jn : #(genInvSet b3) + #(permInvSet ρ) = M := by
            rw [hρ, card_sdiff_of_subset w, Nat.add_sub_of_le (CL w), tM]
          exact j (pm _) (f (u := presGen K b3) (ed (jd hρ (aD b3) w)
            (hρ ▸ subset_sdiff.mpr ⟨subset_union_right.trans su, d2.symm⟩)
            (by rw [hσ, q, u2, hρ, s])) (ihr (rk b3) (by
              rw [← hrk, q]; change n - d.1 < n - c.1
              have := d.2; have : c.1 < d.1 := h3; omega) b3 ρ jn
            (hρ.symm ▸ disjoint_sdiff_self_right) (by rw [hρ, US w]) rfl))
        | r3 hr rvs sb _ =>
          obtain ⟨_, u3, _, ho⟩ := cB g hr; obtain ⟨σ, hσ⟩ := bq sb; let P := cx g.cut 0
          have Ps (k) : P k ⊆ yU τ := subset_trans
            (fun _ h => let ⟨u, a, _, r⟩ := (z1.mp h).2
              z1.mpr ⟨MU _, u, a, u.2, r⟩)
            (u3 ▸ union_subset hs (rvs.trans sdiff_subset))
          have Pe (k) (hk : k < g.arity - 1) :
              P (k + 1) = P k ∪ genInvSet (zQ g ⟨k, hk⟩) := by
            simp only [P, cM, Nat.zero_le, true_and]; ext
            simp only [mem_union, mem_biUnion, mem_filter, MU, true_and]
            exact ⟨fun ⟨t, h, m⟩ => if e : t.1 = k then inr ((FX e : t = ⟨k, hk⟩) ▸ m)
                else inl ⟨t, by omega, m⟩,
              fun h => h.elim (fun ⟨t, ht, m⟩ => ⟨t, lt_trans ht (lt_succ_self k), m⟩)
                fun m => ⟨⟨k, hk⟩, lt_succ_self k, m⟩⟩
          let b0 := zQ g ⟨0, by omega⟩
          have P1 : P 1 = genInvSet b0 := by
            rw [Pe 0 (by omega), show P 0 = ∅ by ext; simp [P, cx], empty_union]
          have ht (k) (k1 : 1 ≤ k) (kl : k ≤ g.arity - 1) : ∃ ρ, permInvSet ρ = permInvSet τ \ P k ∧
              sEq ((((finRange (g.arity - 1)).drop k).map
                fun t => presGen K (zQ g t)).prod * be K σ) (be K ρ) := by
            induction hd' : g.arity - 1 - k generalizing k with
            | zero => obtain rfl : k = g.arity - 1 := by omega
                      exact ⟨σ, by rw [hσ, u3]; congr 1; simp only [P, cM]; ext
                                   simp only [mem_biUnion, mem_filter, MU, Nat.zero_le,
                                     true_and]; exact exists_congr fun t => by simp [t.2]; omega,
                        1, one_ne_zero, by rw [List.drop_of_length_le (by simp)]; simp⟩
            | succ _ ihk =>
              have hl : k < g.arity - 1 := by omega
              obtain ⟨ρ, hρ, ek⟩ := ihk (k + 1) (by omega) (by omega) (by omega)
              obtain ⟨ρ', hρ'⟩ := bq (es (yC g)
                (a6 τ) k (u3 ▸ hσ ▸ a6 σ))
              refine ⟨ρ', hρ', ?_⟩; rw [f5 _ hl, MA]
              exact f ek (ed (jd hρ' ((aD b0).mono (P1 ▸ fun _ h => let ⟨u, a, b, r⟩ := (z1.mp h).2
                  z1.mpr ⟨MU _, u, a, lt_of_lt_of_le b k1, r⟩)) (Ps k))
                (hρ' ▸ subset_sdiff.mpr ⟨(subset_union_right.trans (Pe k hl).symm.le).trans (Ps _),
                  DL.mpr fun p b a => by
                    obtain ⟨t, ht, m⟩ := mem_biUnion.mp (cM g 0 k ▸ a)
                    exact (ho t _ (mk_lt_mk.mpr (z1.mp ht).2.2) p m p b).false⟩)
                (by rw [hρ, hρ', Pe k hl, s]))
          obtain ⟨ρ, hρ, jq⟩ := ht 1 le_rfl (by omega); obtain ⟨cr, jr, er⟩ := gD (K := K) g hr
          refine f (sw rvs hσ) ?_; rw [← MA, er, ← List.drop_zero (l := finRange _),
            f5 _ (by omega), smul_mul_assoc, MA]
          exact j jr (f jq (ihr (rk b0) (by
            have jp : g.arity ≠ 2 := by omega
            have js : rk b0 ≤ n := by dsimp [rk, b0, zQ, blockChainStep, blockGen]; omega
            have jt : rk g = n + 1 := if_neg jp; omega) b0 ρ
            (by have jh : genInvSet b0 ⊆ yU τ := P1 ▸ Ps 1
                rw [hρ, P1, card_sdiff_of_subset jh, Nat.add_sub_of_le (CL jh), tM])
            (by rw [hρ, P1]; exact disjoint_sdiff_self_right)
            (by rw [hρ, P1, US (P1 ▸ Ps 1)]) rfl))
    · by_cases h1 : π = 1
      · subst h1; refine (jc ⟨by rw [aq]; exact disjoint_empty_right _, ?_⟩).elim
        rw [aq, union_empty]; exact am g
      · obtain ⟨q₀, hπ₁, hl, _⟩ := dq h1; rw [be, dif_neg h1, ← MA]
        by_cases c : Disjoint (genInvSet g) (genInvSet (bT h1).1) ∧
            zK (genInvSet g ∪ genInvSet (bT h1).1)
        · have u : permInvSet π = genInvSet (bT h1).1 ∪ permInvSet (bT h1).2 := by
            rw [hπ₁, US q₀]
          rw [cQ, smul_mul_assoc, MA, (ih _ (by omega) g (bT h1).2 rfl).2
            (fun ⟨d, b⟩ => jc ⟨u ▸ disjoint_union_right.mpr ⟨c.1, d⟩, u ▸
              (union_assoc (genInvSet g) (genInvSet (bT h1).1) (yU (bT h1).2)) ▸
              dp c.2 b (u ▸ a6 π)⟩),
            M0, smul_zero]
        · have mk {x y} (o : x < y ∨ x = y ∧ Even (genDeg x)) (hn : ¬ (Disjoint (genInvSet x)
              (genInvSet y) ∧ zK (genInvSet x ∪ genInvSet y))) :
              presGen K x * presGen K y = 0 :=
            (eq_zero_iff_mem (I := relIdeal K n)).mpr (zO
              (inl (inl ⟨x, y, o, hn, rfl⟩)))
          rw [show presGen K g * presGen K (bT h1).1 = 0 by
            rcases lt_trichotomy g (bT h1).1 with l | eg | l
            · exact mk (inl l) c
            · rw [← eg]; exact (Nat.even_or_odd (genDeg g)).elim
                (fun v => mk (inr ⟨rfl, v⟩) (eg ▸ c))
                fun o => ((pQ K n).map_mul _ _).symm.trans ((congrArg _ (en _ g o)).trans (MZ _))
            · rw [cQ, mk (inl l) fun ⟨d, b⟩ => c ⟨d.symm,
                union_comm (genInvSet (bT h1).1) (genInvSet g) ▸ b⟩]; exact smul_zero _]; exact M1 _
  )
private lemma dH (K : Type u) [Field K] (n : ℕ) : Bijective (b6 K n) ∧ ∀ y, b6 K n
    (∑ π, (y π * ((dX (K := K) π).choose : K)) • be K π) = y := by
  classical
  let S := span K (Set.range (be K (n := n))); have f : S = ⊤ := eq_top_iff.mpr fun x _ => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := relIdeal K n) x
    exact (mul_one (pQ K n y)) ▸ eK (P := fun z => ∀ u ∈ S, pQ K n z * u ∈ S)
      (fun c _ u => by rw [AlgHom.commutes, ← Algebra.smul_def]; exact S.smul_mem c u)
      (fun g _ => span_induction (by
          rintro _ ⟨π, rfl⟩; change presGen K g * be K π ∈ S
          by_cases c : Disjoint (genInvSet g) (yU π) ∧ zK (genInvSet g ∪ yU π)
          · obtain ⟨τ, hτ⟩ := bq c.2
            obtain ⟨a, _, e⟩ := (fK (K := K) g π).1 c.1 τ hτ.symm
            exact e ▸ S.smul_mem a (z8 ⟨τ, rfl⟩)
          · rw [(fK g π).2 c]; exact S.zero_mem) (by simp)
        (fun _ _ _ _ a b => by rw [mul_add]; exact add_mem a b)
        fun c _ _ a => by rw [mul_smul_comm]; exact S.smul_mem c a)
      (fun _ _ a b _ u => by rw [ML, MA]; exact a _ (b _ u))
      (fun _ _ a b _ u => by rw [MD, add_mul]; exact add_mem (a _ u) (b _ u)) y 1
      (subset_span ⟨1, by rw [be, dif_pos rfl]⟩)
  let k (π : Perm (Fin n)) : ℤ := (dX (K := K) π).choose
  have d (y) : b6 K n (∑ π, (y π * (k π : K)) • be K π) = y := by
    rw [map_sum]; refine (sum_congr rfl fun π _ => ?_).trans (b5 y).symm
    have ⟨s, t⟩ : k π * k π = 1 ∧ b6 K n (be K π) = (k π : K) • zB K π :=
      (dX (K := K) π).choose_spec
    rw [MS, t, SM, MA, ← CM, s, Int.cast_one, M2]; rfl
  let g : zI K n →ₗ[K] yP K n := ⟨⟨fun y => ∑ π, (y π * (k π : K)) • be K π,
    fun u v => (sum_congr rfl fun π _ => show ((u π + v π) * _) • _ = _ by
      rw [add_mul, add_smul]).trans SA⟩,
    fun c u => (sum_congr rfl fun π _ => show (c * u π * _) • _ = _ by
      rw [MA, mul_smul]).trans (show _ = c • _ from smul_sum.symm)⟩
  have hl : Function.LeftInverse g (b6 K n) := fun x => by
    refine span_induction ?_ (by rw [MZ, MZ]) (fun _ _ _ _ a b => by rw [MD, MD, a, b])
      (fun c _ _ a => by rw [MS, MS, a]) (show x ∈ S by rw [f]; exact Submodule.mem_top)
    rintro _ ⟨σ, rfl⟩; have ⟨s, t⟩ := (dX (K := K) σ).choose_spec
    rw [t, MS, show g (zB K σ) = (k σ : K) • be K σ from (sum_eq_single σ
      (fun π _ h => by rw [show zB K σ π = 0 from if_neg h, M1, zero_smul])
      fun h => (h (MU σ)).elim).trans (by rw [show zB K σ σ = 1 from if_pos rfl, M3]),
      SM, ← CM, s, Int.cast_one, one_smul]
  exact ⟨⟨hl.injective, fun y => ⟨g y, d y⟩⟩, d⟩
private lemma cZ {a b : zI K n} {π}
  (h : ∀ {σ τ}, Disjoint (permInvSet σ) (permInvSet τ) →
    permInvSet σ ∪ permInvSet τ = permInvSet π → a σ ≠ 0 → b τ ≠ 0 → False) : (a * b) π = 0 :=
  SZ fun _ _ => SZ fun _ _ => by
    split_ifs with c; · exact of_not_not fun z => h c.1 c.2 (fun e => z (by simp [e]))
                          fun e => z (by simp [e])
    · rfl
end PresProofs
private noncomputable def dR (K : Type u) [Field K] (n : ℕ) :
    GradedAlgEquiv K (presentedDeg K n) (permInversionDeg K n) where
  toAlgEquiv := AlgEquiv.ofBijective (b6 K n) (dH K n).1
  map_mem_deg p a := by
    obtain ⟨j, k⟩ := dH K n; have r (π) : be K π ∈ presentedDeg K n #(permInvSet π) := by
      induction hm : #(permInvSet π) using Nat.strongRecOn generalizing π with
      | ind _ ih =>
        by_cases f : π = 1
        · subst f; exact ⟨1, subset_span ⟨[], by rw [← hm, aq n]; rfl, rfl⟩,
            by rw [be, dif_pos rfl]; exact map_one (pQ K n)⟩
        · obtain ⟨w, z, hl, _⟩ := dq f; obtain ⟨y, q, s⟩ := ih _ (hm ▸ hl) _ rfl
          refine ⟨fgcGen K genDeg (bT f).1 * y, eM
            (P := fun l => (l.map genDeg).sum = genDeg (bT f).1)
            (Q := fun l => (l.map genDeg).sum = #(permInvSet (bT f).2))
            (fun _ _ a b => ?_) (subset_span ⟨[(bT f).1], by simp, by simp⟩) q,
            by rw [be, dif_neg f, ← s]; rfl⟩
          rw [← hm, List.map_append, List.sum_append, a, b, genDeg, z, card_sdiff_of_subset w,
            Nat.add_sub_of_le (CL w)]
    refine ⟨?_, fun ha => ?_⟩
    · change a ∈ map (pQ K n).toLinearMap _ → _
      rintro ⟨y, q, rfl⟩; refine span_induction ?_ (by rw [MZ, MZ]; exact fun _ _ => rfl)
        (fun _ _ _ _ u v => by simp only [AlgHom.toLinearMap_apply, MD]; exact add_mem u v)
        (fun c _ _ u => by simp only [AlgHom.toLinearMap_apply, MS]; exact smul_mem _ c u) q
      clear q; rintro _ ⟨l, rfl, rfl⟩; induction l with
      | nil =>
        intro π ne; rw [AlgEquiv.ofBijective_apply]
        simp only [List.map_nil, List.prod_nil, AlgHom.toLinearMap_apply, map_one]
        exact if_neg fun e : π = 1 => ne (by rw [e, aq n]; rfl)
      | cons g t ih =>
        intro π ne; rw [AlgEquiv.ofBijective_apply]
        simp only [List.map_cons, List.prod_cons, AlgHom.toLinearMap_apply, ML]
        change (b6 K n (presGen K g) * b6 K n _) π = 0; exact cZ fun {σ τ} d u x y => ne <| by
          rw [← u, CU d, show #(permInvSet σ) = genDeg g from of_not_not
            fun h => x (dc (K := K) g ▸ if_neg fun e : σ = genPerm g => h (by rw [e, a4]; rfl)),
            show #(yU τ) = (t.map genDeg).sum from of_not_not fun h => y (ih τ h)]; rfl
    · rw [← j.1 (k (b6 K n a))]; exact sum_mem fun π _ =>
        if c : #(yU π) = p then smul_mem _ _ (c ▸ r π)
        else by
          rw [show b6 K n a π = 0 from ha π c, M1, zero_smul]; exact zero_mem _

theorem presentedAlgebra_iso_permInversionAlgebra (K : Type u) [Field K] (n : ℕ) :
    Nonempty (GradedAlgEquiv K (presentedDeg K n) (permInversionDeg K n)) :=
  ⟨dR K n⟩

theorem mathoverflow_390465 (K : Type u) [Field K] (n : ℕ) (_hn : 2 ≤ n)
    (hchar : ringChar K = 0 ∨ n * (n ^ 2 - 1) / 24 < ringChar K) :
    Nonempty (GradedAlgEquiv K (presentedDeg K n)
      (cohomologyDeg K (strictUpperTriangular K n))) :=
  let ⟨e₁⟩ := presentedAlgebra_iso_permInversionAlgebra K n
  let ⟨e₂⟩ := sln_cohomology_iso_permInversionAlgebra K n hchar
  ⟨⟨e₁.1.trans e₂.1, fun p a => (e₁.2 p a).trans (e₂.2 p _)⟩⟩

theorem mathoverflow_390465_charZero (K : Type u) [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (GradedAlgEquiv K (presentedDeg K n)
      (cohomologyDeg K (strictUpperTriangular K n))) :=
  mathoverflow_390465 K n hn (inl (ringChar.eq_zero (R := K)))
end TypeAPresentation
section CubicPresentation
open Submodule
def oscFun (r i : ℕ) : ℕ :=
  if i = 0 then 1 else if i % 2 = 0 then i - 2 else if i + 2 < r then i + 2
  else if i + 2 = r then r - 1 else r - 2
def oscInv (r j : ℕ) : ℕ :=
  if j = 1 then 0 else if j + 1 = r ∧ r % 2 = 1 then r - 2
  else if j + 2 = r ∧ r % 2 = 0 then r - 1 else if j % 2 = 0 then j + 2 else j - 2
lemma gW {r : ℕ} (hr : 4 ≤ r) (i : Fin r) : oscFun r i.1 < r := by
  have := i.2; dsimp only [oscFun]; split_ifs <;> omega
lemma e9 {r : ℕ} (hr : 4 ≤ r) (j : Fin r) : oscInv r j.1 < r := by
  have := j.2; dsimp only [oscInv]; split_ifs <;> omega
lemma fX {r : ℕ} (hr : 4 ≤ r) (i : Fin r) : oscInv r (oscFun r i.1) = i.1 := by
  have := i.2; dsimp [oscFun]; split_ifs with h
  · rw [h]; rfl
  all_goals dsimp only [oscInv]; split_ifs <;> omega
lemma eA {r : ℕ} (hr : 4 ≤ r) (j : Fin r) : oscFun r (oscInv r j.1) = j.1 := by
  have := j.2; dsimp only [oscInv]; split_ifs with h1 h2 h3 h4
  · exact h1.symm
  · rw [oscFun, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · rw [oscFun, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  · rw [oscFun, if_neg (by omega), if_pos (by omega)]; omega
  · rw [oscFun, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
def oscSimple {r : ℕ} (hr : 4 ≤ r) : Perm (Fin r) :=
  ⟨fun i => ⟨oscFun r i.1, gW hr i⟩, fun j => ⟨oscInv r j.1, e9 hr j⟩,
   fun i => Fin.ext (fX hr i), fun j => Fin.ext (eA hr j)⟩
lemma c5 {r : ℕ} (hr : 4 ≤ r) : IsSimplePerm (oscSimple hr) := by
  refine ⟨by omega, fun a b j k ⟨c, h⟩ => or_iff_not_imp_left.mpr fun h1 => of_not_not fun nb => ?_⟩
  have d (x y z) (h0 : a ≤ x ∧ x < b ∧ a ≤ y ∧ y < b ∧ z < r)
      (hz : oscFun r x ≤ z ∧ z ≤ oscFun r y) (hn : ¬ (a ≤ oscInv r z ∧ oscInv r z < b)) : False :=
        by
    have h1 : c ≤ oscFun r x := ((h ⟨x, by omega⟩).mp ⟨h0.1, h0.2.1⟩).1
    have p : oscFun r y < c + (b - a) := ((h ⟨y, by omega⟩).mp ⟨h0.2.2.1, h0.2.2.2.1⟩).2
    have q : oscFun r (oscInv r z) = z := eA hr ⟨z, h0.2.2.2.2⟩
    have f : c ≤ (oscSimple hr ⟨oscInv r z, e9 hr ⟨z, h0.2.2.2.2⟩⟩).1 := by
      change c ≤ oscFun r (oscInv r z); omega
    have g : (oscSimple hr ⟨oscInv r z, e9 hr ⟨z, h0.2.2.2.2⟩⟩).1 < c + (b - a) := by
      change oscFun r (oscInv r z) < c + (b - a); omega
    exact hn ((h ⟨oscInv r z, e9 hr ⟨z, h0.2.2.2.2⟩⟩).mpr ⟨f, g⟩)
  have ni {z} (hn : (z = 1 → a > 0) ∧ (z + 1 = r ∧ r % 2 = 1 → ¬(a ≤ r - 2 ∧
      r - 2 < b)) ∧ (z + 2 = r ∧ r % 2 = 0 → ¬(a ≤ r - 1 ∧ r - 1 < b)) ∧ (z % 2 = 0 → ¬(a ≤ z + 2 ∧
      z + 2 < b)) ∧ (z % 2 ≠ 0 → ¬(a ≤ z - 2 ∧ z - 2 < b))) : ¬(a ≤ oscInv r z ∧ oscInv r z < b) :=
    by rw [oscInv]; split_ifs <;> omega
  by_cases s : 0 < a
  · exact if e : a % 2 = 0
      then d a (a + 1) (a - 1) (by omega) ⟨by rw [oscFun, if_neg (by omega), if_pos e]; omega,
        by rw [oscFun, if_neg (by omega), if_neg (by omega)]; split_ifs <;> omega⟩ (ni (by omega))
      else d (a + 1) a a (by omega) ⟨by rw [oscFun, if_neg (by omega), if_pos (by omega)]; omega,
        by rw [oscFun, if_neg (by omega), if_neg e]; split_ifs <;> omega⟩ (ni (by omega))
  obtain rfl : a = 0 := by omega
  by_cases t : b < 4
  · exact d (if b = 2 then 0 else 2) 1 2 (by split_ifs <;> omega)
      ⟨by dsimp only [oscFun]; split_ifs <;> omega, by
        rw [oscFun, if_neg one_ne_zero, if_neg (by omega), if_pos (by omega)]; omega⟩
      (ni (by omega))
  · exact if e : b % 2 = 0
      then d (b - 2) (b - 1) (b - 2) (by omega)
        ⟨by rw [oscFun, if_neg (by omega), if_pos (by omega)]; omega,
         by rw [oscFun, if_neg (by omega), if_neg (by omega)]; split_ifs <;> omega⟩ (ni (by omega))
      else d (b - 3) (b - 2) (b - 1) (by omega)
        ⟨by rw [oscFun, if_neg (by omega), if_pos (by omega)]; omega,
         by rw [oscFun, if_neg (by omega), if_neg (by omega)]; split_ifs <;> omega⟩ (ni (by omega))
def oscGen {n r : ℕ} (hr : 4 ≤ r) (c : Fin (r + 1) → Fin (n + 1)) (hc : StrictMono c) :
    GenIndex n :=
  ⟨r, c, hc, oscSimple hr, c5 hr, fun h => Nat.one_ne_zero
    (congrArg (fun σ : Perm (Fin r) => (σ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hr⟩).1) h)⟩
private lemma cC {n r : ℕ} (hr : 4 ≤ r) (c : Fin (r + 1) → Fin (n + 1))
  (hc : StrictMono c) : oscGen hr c hc < genRev (oscGen hr c hc) := by
  refine Prod.Lex.right _ (Prod.Lex.right _ ?_)
  have a : (genRev (oscGen hr c hc)).quot = permRev (oscSimple hr) := if_pos hr
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
  change List.Lex (· < ·) (List.ofFn fun i : Fin (m + 4) => (oscSimple hr i).1)
    (List.ofFn fun i : Fin (m + 4) => ((genRev (oscGen hr c hc)).quot i).1)
  rw [a]; (conv_lhs => rw [List.ofFn_succ]); (conv_rhs => rw [List.ofFn_succ]); exact .rel (by
  change oscFun (m + 4) 0 < m + 4 - 1 - oscFun (m + 4) 0; simp [oscFun])
def relR3a (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ (g : GenIndex n) (hr : 4 ≤ g.arity), let o := oscGen hr g.cut g.cut_strictMono
    g < genRev g ∧ g ≠ o ∧
    x = fgcGen K genDeg g * fgcGen K genDeg (genRev g) -
        ((r3Sign g * r3Sign o : ℤ) : K) • (fgcGen K genDeg o * fgcGen K genDeg (genRev o))}
def relR3b (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ (c : Fin 5 → Fin (n + 1)) (hc : StrictMono c), let o := oscGen (le_refl 4) c hc
    x = fgcGen K genDeg o * fgcGen K genDeg (genRev o) -
        (r3Sign o : K) • (fgcGen K genDeg (blockChainStep o ⟨0, Nat.zero_lt_succ 2⟩) *
          fgcGen K genDeg (blockChainStep o ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) *
          fgcGen K genDeg (blockChainStep o ⟨2, lt_succ_self 2⟩))} ∪
  {x | ∃ (m : ℕ) (c : Fin (m + 6) → Fin (n + 1)) (hc : StrictMono c),
    let o := oscGen (Nat.le_add_left 4 (m + 1)) c hc
    let o' := oscGen (Nat.le_add_left 4 m) (fun i => c i.succ) (hc.comp Fin.strictMono_succ)
    x = fgcGen K genDeg o * fgcGen K genDeg (genRev o) - ((r3Sign o * r3Sign o' : ℤ) : K) •
          (fgcGen K genDeg (blockChainStep o ⟨0, Nat.zero_lt_succ (m + 3)⟩) *
            (fgcGen K genDeg o' * fgcGen K genDeg (genRev o')))}
def CubicDefiningRel (K : Type u) [Field K] (n : ℕ) :
    Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  relR1 K n ∪ relR2 K n ∪ relR3a K n ∪ relR3b K n
def cubicRelIdeal (K : Type u) [Field K] (n : ℕ) :
    Ideal (FreeGradedCommAlgebra K (GenIndex n) genDeg) := Ideal.span (CubicDefiningRel K n)

theorem cubicRelIdeal_eq_relIdeal (K : Type u) [Field K] (n : ℕ) :
    cubicRelIdeal K n = relIdeal K n :=
  let j (g : yX n) := zF K genDeg g * zF K genDeg (genRev g)
  let a (g : yX n) := j g - (r3Sign g : K) • blockChainProd K g
  have b (g h : yX n) (u : zG K (yX n) genDeg) :
      j g - ((r3Sign g * r3Sign h : ℤ) : K) • (u * j h) =
        j g - (r3Sign g : K) • (u * blockChainProd K h) -
          (((r3Sign g * r3Sign h : ℤ) : K) • u) * a h := by
    have ht : (r3Sign h : K) * (r3Sign h : K) = 1 := by rw [← CM, r3Sign, au, Int.cast_one]
    dsimp only [a]; rw [smul_mul_assoc, mul_sub, smul_sub, mul_smul_comm, SM, CM, MA, ht, M2]; abel
  have w (c : Fin 5 → Fin (n + 1)) (hc : StrictMono c) :
      let o := oscGen (le_refl 4) c hc
      blockChainProd K o = zF K genDeg (zQ o ⟨0, Nat.zero_lt_succ 2⟩) *
        zF K genDeg (zQ o ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) *
        zF K genDeg (zQ o ⟨2, lt_succ_self 2⟩) := by
    intro o; have : finRange (o.arity - 1) = [⟨0, Nat.zero_lt_succ 2⟩,
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, ⟨2, lt_succ_self 2⟩] := rfl
    rw [blockChainProd, this]; simp [mul_assoc]
  have x (m : ℕ) (c : Fin (m + 6) → Fin (n + 1)) (hc : StrictMono c) :
      let o := oscGen (Nat.le_add_left 4 (m + 1)) c hc
      blockChainProd K o = zF K genDeg (zQ o ⟨0, Nat.zero_lt_succ (m + 3)⟩) *
        blockChainProd K (oscGen (Nat.le_add_left 4 m) (fun i => c i.succ)
          (hc.comp Fin.strictMono_succ)) := by
    intro o; dsimp only [blockChainProd]; let f (t : Fin (m + 4)) := zF K genDeg (zQ o t)
    change ((finRange (m + 4)).map f).prod = _ * ((finRange (m + 3)).map _).prod
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]; rfl
  have d {g : yX n} (hr : 4 ≤ g.arity) (hl : g < genRev g) : a g ∈ relIdeal K n :=
    Ideal.subset_span (inr ⟨g, hr, hl, rfl⟩)
  (by
  refine LA (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ (((h | h) | ⟨g, hr, hl, _, rfl⟩) | (⟨c, hc, rfl⟩ | ⟨m, c, hc, rfl⟩))
    · exact Ideal.subset_span (inl (inl h))
    · exact Ideal.subset_span (inl (inr h))
    · have e := b g (oscGen hr g.cut g.cut_strictMono) 1; simp only [M3, smul_one_mul] at e
      let o : yX n := oscGen hr g.cut g.cut_strictMono
      have p : a o ∈ relIdeal K n := d (g := o) hr (cC hr g.cut g.cut_strictMono)
      have r : ((r3Sign g * r3Sign o : ℤ) : K) • a o ∈ relIdeal K n :=
        ((relIdeal K n).restrictScalars K).smul_mem _ p
      rw [e]; exact sub_mem (d hr hl) r
    · have h := d (le_refl 4) (cC (le_refl 4) c hc); dsimp only [a] at h
      rwa [w c hc] at h
    · rw [b, ← x m c hc]; exact sub_mem (d (Nat.le_add_left 4 _) (cC _ c hc))
        (Ideal.mul_mem_left _ _ (d (Nat.le_add_left 4 m) (cC _ _ _)))
  · rintro _ ((h | h) | ⟨g, hr, hl, rfl⟩)
    · exact Ideal.subset_span (inl (inl (inl h)))
    · exact Ideal.subset_span (inl (inl (inr h)))
    · have q (k) (c : Fin (k + 5) → Fin (n + 1)) (hc : StrictMono c) :
          a (oscGen (Nat.le_add_left 4 k) c hc) ∈ cubicRelIdeal K n := by
        induction k with
        | zero =>
          dsimp only [a]; rw [w c hc]; exact Ideal.subset_span (inr (inl ⟨c, hc, rfl⟩))
        | succ m ih =>
          let y := oscGen (Nat.le_add_left 4 (m + 1)) c hc
          let o0 := oscGen (Nat.le_add_left 4 m) (fun i => c i.succ) (hc.comp Fin.strictMono_succ)
          have h : _ ∈ cubicRelIdeal K n := Ideal.subset_span (inr (inr ⟨m, c, hc, rfl⟩))
          rw [b, ← x m c hc] at h
          have hm := Ideal.mul_mem_left (cubicRelIdeal K n) (((r3Sign y * r3Sign o0 : ℤ) : K) •
            zF K genDeg (zQ y ⟨0, Nat.zero_lt_succ (m + 3)⟩))
            (ih (fun i => c i.succ) (hc.comp Fin.strictMono_succ))
          have s := (cubicRelIdeal K n).add_mem h hm; rwa [sub_add_cancel] at s
      have p : a (oscGen hr g.cut g.cut_strictMono) ∈ cubicRelIdeal K n := by
        obtain ⟨k, z⟩ : ∃ k, g.arity = k + 4 := ⟨g.arity - 4, by omega⟩
        rcases g with ⟨_, ct, sm, _, _, _⟩; dsimp at z; subst z; exact q k ct sm
      by_cases e : g = oscGen hr g.cut g.cut_strictMono; · exact e ▸ p
      let o := oscGen hr g.cut g.cut_strictMono
      have h : _ ∈ cubicRelIdeal K n := Ideal.subset_span (inl (inr ⟨g, hr, hl, e, rfl⟩))
      have i := b g o 1; simp only [M3, smul_one_mul] at i; rw [i] at h
      have r : ((r3Sign g * r3Sign o : ℤ) : K) • a o ∈ cubicRelIdeal K n :=
        ((cubicRelIdeal K n).restrictScalars K).smul_mem _ p
      have s := (cubicRelIdeal K n).add_mem h r; rwa [sub_add_cancel] at s)
instance instCubicRelIdealTwoSided (K : Type u) [Field K] (n : ℕ) :
    (cubicRelIdeal K n).IsTwoSided := (cubicRelIdeal_eq_relIdeal K n).symm ▸ inferInstance
abbrev CubicPresentedAlgebra (K : Type u) [Field K] (n : ℕ) :=
  FreeGradedCommAlgebra K (GenIndex n) genDeg ⧸ cubicRelIdeal K n
def cubicPresentedDeg (K : Type u) [Field K] (n p : ℕ) : Submodule K (CubicPresentedAlgebra K n) :=
  map (mkₐ K (cubicRelIdeal K n)).toLinearMap (fgcDeg K (@genDeg n) p)
private lemma d7 {K : Type u} [Field K] {n : ℕ} (a b : yX n) :
  fgcGen K genDeg a * fgcGen K genDeg b ∈ fgcWord K (@genDeg n) 2 :=
  subset_span ⟨[a, b], rfl, by simp⟩

theorem sln_cubic_minimal_presentation (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n)
    (hchar : ringChar K = 0 ∨ n * (n ^ 2 - 1) / 24 < ringChar K) :
    (∀ x ∈ relR1 K n ∪ relR2 K n ∪ relR3a K n, x ∈ fgcWord K (@genDeg n) 2) ∧
    (∀ x ∈ relR3b K n, x ∈ fgcWord K (@genDeg n) 2 ⊔ fgcWord K (@genDeg n) 3) ∧
    cubicRelIdeal K n = relIdeal K n ∧
    Nonempty (GradedAlgEquiv K (cubicPresentedDeg K n)
      (cohomologyDeg K (strictUpperTriangular K n))) := by
  have e (a b c) : zF K genDeg a * (zF K genDeg b * zF K genDeg c) ∈
      fgcWord K (@genDeg n) 3 := subset_span ⟨[a, b, c], rfl, by simp⟩
  refine ⟨?_, ?_, cubicRelIdeal_eq_relIdeal K n, ?_⟩
  · rintro _ ((⟨a, b, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩)
    · exact d7 a b
    all_goals exact sub_mem (d7 _ _) (smul_mem _ _ (d7 _ _))
  · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩)
    · rw [MA]
      exact sub_mem (mem_sup_left (d7 _ _)) (smul_mem _ _ (mem_sup_right (e _ _ _)))
    · exact sub_mem (mem_sup_left (d7 _ _)) (smul_mem _ _ (mem_sup_right (e _ _ _)))
  · let f := Ideal.quotientEquivAlgOfEq K (cubicRelIdeal_eq_relIdeal K n)
    obtain ⟨e1⟩ := mathoverflow_390465 K n hn hchar
    exact ⟨⟨f.trans e1.1, fun p _ => (Iff.intro (fun ⟨y, d, h⟩ => ⟨y, d, h ▸ rfl⟩)
      fun ⟨y, d, h⟩ => ⟨y, d, f.injective (h ▸ rfl)⟩).trans (e1.2 p _)⟩⟩
end CubicPresentation
section MinimalityAndDichotomy
open Finset Submodule
def permInversionAugIdeal (K : Type u) [Field K] (n : ℕ) :
    Submodule K (PermInversionAlgebra K n) where
  carrier := {a | a 1 = 0}
  add_mem' {_ _} ha hb := (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
  zero_mem' := rfl
  smul_mem' c {_} ha := (congrArg (c * ·) ha).trans (mul_zero c)
noncomputable def cohomologyAugSubspace (K : Type u) [Field K] (L : Type v) [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] : Submodule K (CohomologyAlgebra K L) :=
  ⨆ p ∈ {q : ℕ | 1 ≤ q}, cohomologyDeg K L p
def maxGenDegVal (n : ℕ) : ℕ :=
  if n < 2 then 0 else if n = 2 then 1 else if n = 3 then 2
  else if n = 4 then 4 else (n - 1).choose 2
private lemma fM {n : ℕ} (g : yX n) : g.arity ≤ n :=
  ET (dQ g (last g.arity)) (Nat.le_of_lt_succ (g.cut _).2)
private lemma dw {n : ℕ} (g : yX n) : 1 ≤ genDeg g ∧ genDeg g ≤ maxGenDegVal n := by
  refine ⟨(aD g).card_pos, ?_⟩
  have := ET g.quot_simple.1 (fM g); have r := (g.cut (last g.arity)).2; rcases aK g with h2 | h4
  · have j : 1 < g.arity := by omega
    let w : Fin (g.arity + 1) := ⟨1, Nat.lt_succ_of_lt j⟩; rw [bS g h2, d6]
    set a := (g.cut w).1 - (g.cut 0).1; set b := (g.cut (last g.arity)).1 - (g.cut w).1
    have : a + b ≤ n := by
      have := zJ.mp (yC g (show 0 < w from mk_lt_mk.mpr one_pos))
      have := zJ.mp (yC g (show w < last _ from mk_lt_mk.mpr j)); omega
    have h4 : 4 * (a * b) ≤ n * n :=
      (show 4 * (a * b) ≤ (a + b) * (a + b) by zify; nlinarith [sq_nonneg ((a : ℤ) - b)]).trans
        (Nat.mul_le_mul ‹a + b ≤ n› ‹a + b ≤ n›)
    rw [maxGenDegVal, if_neg (by omega)]
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | h5
    · rw [if_pos rfl]; omega
    · rw [if_neg (by omega), if_pos rfl]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      have : (k + 4) * (k + 3) = 2 * (k + 4).choose 2 := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]; rfl
      have : (k + 5) * (k + 5) = k * k + 10 * k + 25 ∧ (k + 4) * (k + 3) = k * k + 7 * k + 12 :=
        ⟨by ring, by ring⟩
      change 4 * (a * b) ≤ (k + 5) * (k + 5) at h4; change a * b ≤ (k + 4).choose 2; omega
  · let c (k : ℕ) : ℤ := if h : k ≤ g.arity then (g.cut ⟨k, Nat.lt_succ_of_le h⟩).1 else 0
    let m (u : Fin g.arity) := (g.cut u.succ).1 - (g.cut u.castSucc).1
    have y (u) : 1 ≤ m u := Nat.sub_pos_of_lt (yC g u.castSucc_lt_succ)
    let M := (g.cut (last g.arity)).1 - (g.cut 0).1; have hs : ∑ u, m u = M := by
      have h := sum_range_sub c g.arity
      rw [← Fin.sum_univ_eq_sum_range, sum_congr rfl fun u _ => show c (u.1 + 1) - c u.1 = m u by
        have j : u.1 + 1 ≤ g.arity := u.2; have h2 : u.1 ≤ g.arity := u.2.le
        have : (g.cut ⟨u.1, Nat.lt_succ_of_le h2⟩).1 < (g.cut ⟨u.1 + 1, Nat.lt_succ_of_le j⟩).1 :=
          yC g u.castSucc_lt_succ
        change (if h : u.1 + 1 ≤ g.arity then _ else _) - (if h : u.1 ≤ g.arity then _ else _) =
          (((g.cut u.succ).1 - (g.cut u.castSucc).1 : ℕ) : ℤ)
        rw [dif_pos j, dif_pos h2]
        change _ = (((g.cut ⟨u.1 + 1, _⟩).1 - (g.cut ⟨u.1, _⟩).1 : ℕ) : ℤ); omega,
        show c g.arity - c 0 = M by
          have : (g.cut 0).1 ≤ (g.cut (last g.arity)).1 := (yC g).monotone (Fin.zero_le _)
          dsimp only [c]; rw [dif_pos le_rfl, dif_pos (Nat.zero_le _)]
          change ((g.cut (last g.arity)).1 : ℤ) - (g.cut 0).1 = M; omega] at h
      exact_mod_cast h
    let τ := permRev g.quot; have hτ := aH g.quot_simple
    let E (S : Finset (Fin g.arity)) := {e ∈ yU τ | e.1.1 ∈ S ∧ e.1.2 ∈ S}
    have ht (k) (j : 1 ≤ k) (hr : k ≤ g.arity) :
        ∃ S, #S = k ∧ (2 ≤ k → ∑ u ∈ S, m u ≤ 1 + ∑ e ∈ E S, m e.1.1 * m e.1.2) := by
      induction k with
      | zero => omega
      | succ k ih => cases k with
        | zero => exact ⟨{⟨0, by omega⟩}, card_singleton _, by omega⟩
        | succ k =>
          obtain ⟨S, sc, bd⟩ := ih (by omega) (Nat.le_of_lt hr); obtain ⟨u, hu, v, hv, he⟩ :
              ∃ u ∈ S, ∃ v ∉ S, (u < v ∧ τ v < τ u) ∨ (v < u ∧ τ u < τ v) := of_not_not fun h =>
            if h2 : 2 ≤ #S then aQ h4 hτ S h2 (by omega) fun z hz =>
              inr fun x t e => h ⟨x, t, z, hz, e.symm⟩
            else aQ h4 hτ Sᶜ (by rw [card_compl, FF]; omega)
              (by rw [card_compl, FF]; omega) fun z hz => inr fun x t e =>
              h ⟨z, of_not_not (mem_compl.not.mp hz), x, mem_compl.mp t, e⟩
          obtain ⟨e, he, ne, em⟩ :
              ∃ e ∈ E (insert v S), e ∉ E S ∧ m e.1.1 * m e.1.2 = m u * m v := he.elim
            (fun ⟨l, q⟩ => ⟨mkPosPair u v l, by simp [E, a9, q, aY, hu], by simp [E, aY, hv], rfl⟩)
            fun ⟨l, q⟩ => ⟨mkPosPair v u l, by simp [E, a9, q, aY, hu],
              by simp [E, aY, hv], mul_comm _ _⟩
          have le := sum_le_sum_of_subset (f := fun x => m x.1.1 * m x.1.2) (insert_subset_iff.mpr
            ⟨he, show E S ⊆ E (insert v S) from fun _ t => by
              obtain ⟨a, b1, b2⟩ := z1.mp t
              exact z1.mpr ⟨a, mem_insert_of_mem b1, mem_insert_of_mem b2⟩⟩)
          rw [sum_insert ne, em] at le; refine ⟨insert v S, by rw [CN hv, sc], fun _ => ?_⟩
          rw [sum_insert hv]; cases k with
          | zero => obtain ⟨_, rfl⟩ := card_eq_one.mp sc; cases z6.mp hu
                    rw [sum_singleton]; have jf := y u; have jg := y v
                    have je : m u + m v ≤ m u * m v + 1 := by
                      obtain ⟨a, ha⟩ : ∃ a, m u = a + 1 := ⟨m u - 1, by omega⟩
                      obtain ⟨b, hb⟩ : ∃ b, m v = b + 1 := ⟨m v - 1, by omega⟩
                      rw [ha, hb]; linarith [Nat.zero_le (a * b)]
                    omega
          | succ _ => linarith [bd (by omega), Nat.le_mul_of_pos_left (m v) (y u)]
    obtain ⟨S, sc, bd⟩ := ht g.arity (by omega) le_rfl
    obtain rfl := eq_univ_of_card S (sc.trans (FF _).symm)
    have hq : (genRev g).quot = τ := if_pos h4; let B (e : yV g.arity) : Finset (yV n) :=
      {p | (g.cut e.1.1.castSucc).1 ≤ p.1.1.1 ∧ p.1.1.1 < (g.cut e.1.1.succ).1 ∧
        (g.cut e.1.2.castSucc).1 ≤ p.1.2.1 ∧ p.1.2.1 < (g.cut e.1.2.succ).1}
    have rc : #(genInvSet (genRev g)) = ∑ e ∈ yU τ, m e.1.1 * m e.1.2 := by
      rw [show genInvSet (genRev g) = (permInvSet τ).biUnion B from ext fun _ => by
          simp only [B, ah, mem_biUnion, a9, mem_filter, MU,
            true_and]; exact ⟨fun ⟨u, v, a, b, d⟩ => ⟨mkPosPair u v a, hq ▸ b, d⟩,
              fun ⟨e, b, d⟩ => ⟨e.1.1, e.1.2, e.2, hq.symm ▸ b, d⟩⟩,
        card_biUnion fun _ _ _ _ ne => DL.mpr fun _ a b => ne <| by
          have a := (z1.mp a).2; have b := (z1.mp b).2; exact SX (PX (aU g a.1 a.2.1 b.1 b.2.1)
            (aU g a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2))]
      exact sum_congr rfl fun e _ => eZ (aR g e.2)
        (ET ((yC g).monotone (Fin.le_last _)) (Nat.le_of_lt_succ r))
    have mb : M ≤ 1 + #(genInvSet (genRev g)) := by simpa [hs, rc, E] using bd (by omega)
    obtain ⟨hd, jc, _⟩ := cB g h4; have jh : genDeg g + #(genInvSet (genRev g)) ≤ M.choose 2 := by
      rw [genDeg, ← CU hd, jc, ← fH (n := n) (g.cut 0).1 _ (Nat.le_of_lt_succ r)]
      exact CL fun _ p => let ⟨_, _, _, a, _, _, b⟩ := (z1.mp p).2
        z1.mpr ⟨MU _, ET ((yC g).monotone (Fin.zero_le _)) a, b⟩
    have : 4 ≤ M := by
      have := sum_le_sum (s := (univ : Finset (Fin g.arity))) fun u _ => y u
      simp [hs] at this; omega
    obtain ⟨q, jd⟩ : ∃ q, M = q + 4 := ⟨M - 4, by omega⟩
    have jj : M.choose 2 = (q + 3).choose 2 + (q + 3) := by
      rw [jd, show q + 4 = (q + 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
        add_comm]
    have le : genDeg g ≤ (n - 1).choose 2 := ET (show genDeg g ≤ (q + 3).choose 2 by omega)
      (Nat.choose_le_choose 2 (by omega))
    have := fM g; dsimp [maxGenDegVal]; split_ifs with _ _ _ e
    any_goals omega
    · exact le.trans (by subst e; norm_num)
section PiaHelpers
variable {K : Type u} [Field K] {n : ℕ}
private lemma f6 {π : Perm (Fin n)} (h : π ≠ 1) : (permInvSet π).Nonempty :=
  nonempty_iff_ne_empty.mpr fun e => h (ak n (e.trans (aq n).symm))
private lemma gM (g : yX n) : genPerm g ≠ 1 := fun h =>
  (aD g).ne_empty (a4 g ▸ h ▸ aq n)
private lemma gF : Injective (@genPerm n) := fun _ _ h =>
  cA n (by rw [← a4, h, a4])
private lemma h8 {a : zI K n} (b) (ha : a 1 = 0) : (a * b) 1 = 0 :=
  cZ fun {σ _} _ u x _ => x (by rw [show σ = 1 from of_not_not fun e => (f6 e).ne_empty
    (subset_empty.mp (aq n ▸ u ▸ subset_union_left)), ha])
private lemma fN {a b : zI K n} (ha : a 1 = 0) (hb : b 1 = 0)
  (g : yX n) : (a * b) (genPerm g) = 0 :=
  cZ fun d u x y => (dm g (a6 _)
    (a6 _) d (u.trans (a4 g))).elim
    (fun e => (f6 fun r => x (by rw [r, ha])).ne_empty e)
    fun e => (f6 fun r => y (by rw [r, hb])).ne_empty e
private lemma gN {ι : Type*} (s : Finset ι) (f : ι → zI K n) (π) :
  (∑ i ∈ s, f i) π = ∑ i ∈ s, f i π :=
  map_sum (AddMonoidHom.mk' (fun a : zI K n => a π) fun _ _ => rfl) f s
private lemma eB {n : ℕ} (y : 2 ≤ n) : ∃ g : yX n, genDeg g = maxGenDegVal n := by
  by_cases x : n < 5
  · refine ⟨blockGen 0 ⟨n / 2, by omega⟩ (last n) (zJ.mpr (show 0 < n / 2 by omega))
      (zJ.mpr (show n / 2 < n by omega)), ?_⟩
    rw [d6]; dsimp only [maxGenDegVal, last]
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl <;> norm_num
  · have c : 4 ≤ n := by omega
    let σ := oscSimple c; let g := genRev (oscGen c id fun _ _ h => h)
    have f : maxGenDegVal n = (n - 1).choose 2 := by dsimp only [maxGenDegVal]; split_ifs <;> omega
    have a {p : yV n} (hp : p ∈ yU σ) :
        p.1.1.1 = 0 ∧ p.1.2.1 = 2 ∨ p.1.1.1 % 2 = 1 ∧ p.1.1.1 + 1 < n ∧
          (p.1.2.1 = p.1.1.1 + 1 ∨ p.1.1.1 + 2 < n ∧ p.1.2.1 = min (p.1.1.1 + 3) (n - 1)) := by
      have h : oscFun n p.1.2.1 < oscFun n p.1.1.1 := a9.mp hp
      have : p.1.1.1 < p.1.2.1 := p.2; have := p.1.2.2
      rw [oscFun, if_neg (by omega : p.1.2.1 ≠ 0)] at h; by_cases e0 : p.1.1.1 = 0
      · rw [oscFun, if_pos e0] at h; split_ifs at h <;> omega
      · by_cases e1 : p.1.1.1 % 2 = 0
        · rw [oscFun, if_neg e0, if_pos e1] at h; split_ifs at h <;> omega
        · rw [oscFun, if_neg e0, if_neg e1] at h
          by_cases e2 : p.1.2.1 % 2 = 0 <;> [rw [if_pos e2] at h; rw [if_neg e2] at h] <;>
            split_ifs at h <;> omega
    let φ (p : yV n) :=
      if p.1.1.1 = 0 then 0 else if p.1.2.1 = p.1.1.1 + 1 then p.1.1.1 else p.1.1.1 + 1
    have j : #(yU σ) ≤ n - 1 := by
      simpa using card_le_card_of_injOn φ
        (fun p hp => mem_range.mpr (by have := a hp; dsimp only [φ]; split_ifs <;> omega))
        fun p hp q hq e => by
          have := a hp; have := a hq; dsimp [φ] at e
          have ⟨u, v⟩ : p.1.1.1 = q.1.1.1 ∧ p.1.2.1 = q.1.2.1 := by
            clear f; split_ifs at e <;> omega
          exact SX (PX (FX u) (FX v))
    have hq : g.quot = permRev σ := if_pos c; have r : n.choose 2 ≤ genDeg g + #(yU σ) := ET
      (by simpa using (fH (n := n) 0 n le_rfl).symm.trans_le (CL fun p _ =>
        z2.mpr ((LG (Fin.val_ne_of_ne (σ.injective.ne p.2.ne))).imp
          (fun h => ah.mpr ⟨p.1.1, p.1.2, p.2, hq.symm ▸ zJ.mpr
            (show n - 1 - (σ p.1.2).1 < n - 1 - (σ p.1.1).1 by have := (σ p.1.2).2; omega),
            le_rfl, lt_succ_self _, le_rfl, lt_succ_self _⟩) a9.mpr)))
      (card_union_le _ _)
    have d := (dw g).2; rw [f] at d ⊢; obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have b : (k + 5).choose 2 = (k + 4).choose 2 + (k + 4) := by
      rw [show k + 5 = (k + 4) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have s : genDeg g ≤ (k + 4).choose 2 := d; have t : #(yU σ) ≤ k + 4 := j
    have w : (k + 4).choose 2 + (k + 4) ≤ genDeg g + #(yU σ) := b ▸ r
    exact ⟨g, LA s (Nat.le_of_add_le_add_right
      (w.trans (Nat.add_le_add_left t (genDeg g))))⟩
private lemma gG {u v : zI K n} (g : yX n) :
  (u * v) (genPerm g) = v 1 * u (genPerm g) + u 1 * v (genPerm g) :=
  have z (w : zI K n) : (w - w 1 • 1) 1 = 0 := by
    change w 1 - w 1 * (if (1 : Perm (Fin n)) = 1 then 1 else 0) = 0; simp
  have k : ((u - u 1 • 1) * (v - v 1 • 1)) (genPerm g) = 0 := fN (z u) (z v) g
  (by
  rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, M3, mul_smul_comm, M2, smul_mul_assoc, M3] at k
  have a : (1 : zI K n) (genPerm g) = 0 := if_neg (gM g)
  have b : ((u * v - v 1 • u) - (u 1 • v - u 1 • v 1 • (1 : zI K n)))
      (genPerm g) = ((u * v) (genPerm g) - v 1 * u (genPerm g)) -
      (u 1 * v (genPerm g) - u 1 * (v 1 * (1 : zI K n) (genPerm g))) := rfl
  rw [b, a, M0, M0, sub_zero] at k; linear_combination k)
open scoped Classical in
private lemma gH (G : Finset (zI K n))
  (r : adjoin K (↑G : Set (zI K n)) = ⊤) :
  Fintype.card (yX n) ≤ G.card :=
  let d : (Perm (Fin n) → K) →ₗ[K] (yX n → K) :=
    { toFun := fun a g => a (genPerm g), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let SG : Submodule K (yX n → K) := span K (G.image (fun a : zI K n =>
    d a) : Set (yX n → K))
  have e : SG = ⊤ := eq_top_iff.mpr fun f _ => by
    have m (x : zI K n) : d x ∈ SG := Algebra.adjoin_induction
      (fun y k => z8 (mem_coe.mpr (z7 _ k)))
      (fun c => by
        rw [show d (algebraMap K (zI K n) c) = 0 from funext fun g => by
          change c * (if genPerm g = 1 then (1 : K) else 0) = 0
          rw [if_neg (gM g), M0]]; exact SG.zero_mem)
      (fun _ _ _ _ a b => SG.add_mem a b)
      (fun u v _ _ p q => by
        rw [show d (u * v) = v 1 • d u + u 1 • d v from funext (gG (u := u) (v := v))]
        exact SG.add_mem (SG.smul_mem _ p) (SG.smul_mem _ q))
      (r.symm ▸ Algebra.mem_top : x ∈ adjoin K (G : Set _))
    have j : d (∑ g, f g • zB K (genPerm g)) = f := funext fun g => by
      change (∑ g', f g' • zB K (genPerm g')) (genPerm g) = f g
      rw [gN, sum_eq_single g (fun g' _ ne => mul_eq_zero_of_right _
        (if_neg (gF.ne ne).symm)) yM]
      change f g * (if genPerm g = genPerm g then (1 : K) else 0) = f g; simp
    exact j ▸ m _
  have h := (finrank_span_finset_le_card (R := K) (G.image fun a : zI K n =>
    d a)).trans card_image_le
  (by
  change finrank K SG ≤ G.card at h; rwa [e, finrank_top, Module.finrank_pi] at h)
end PiaHelpers

/-- Minimal generator count for `H^*(n_n(K), K)`. -/
theorem sln_minHomogGenCard (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (GenIndex n) =
      (n + 1).choose 3 + ∑ r ∈ Finset.Icc 4 n, simplePermCount r * (n + 1).choose (r + 1) ∧
    (∀ G : Finset (PermInversionAlgebra K n),
      (↑G : Set (PermInversionAlgebra K n)) ⊆ (permInversionAugIdeal K n : Set _) →
      adjoin K (↑G : Set (PermInversionAlgebra K n)) = ⊤ →
      Fintype.card (GenIndex n) ≤ G.card) ∧
    (∃ G : Finset (PermInversionAlgebra K n),
      (↑G : Set (PermInversionAlgebra K n)) ⊆ (permInversionAugIdeal K n : Set _) ∧
      adjoin K (↑G : Set (PermInversionAlgebra K n)) = ⊤ ∧
      G.card = Fintype.card (GenIndex n)) ∧
    (∀ g : GenIndex n, 1 ≤ genDeg g ∧ genDeg g ≤ maxGenDegVal n) ∧
    (∃ g : GenIndex n, genDeg g = maxGenDegVal n) := by
  classical
  refine ⟨card_genIndex n, fun G _ => gH G, ?_, dw, eB hn⟩
  let d (g : yX n) := zB K (genPerm g)
  refine ⟨univ.image d, fun _ x => let ⟨g, _, e⟩ := z3.mp x; e ▸ if_neg (gM g).symm,
    eq_top_iff.mpr fun x _ => ?_, (CI _ fun a _ h => gF <| of_not_not
      fun ne => one_ne_zero (α := K)
        (by simpa [d, permBasis, spBasis, ne] using CF h (genPerm a))).trans card_univ⟩
  obtain ⟨y, rfl⟩ := (dH K n).1.2 x
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := relIdeal K n) y
  exact eK (P := fun w => b6 K n (pQ K n w) ∈ adjoin K _)
      (fun c => by simp only [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
      (fun g => (dc (K := K) g).symm ▸ subset_adjoin (by simp [d]))
      (fun _ _ a b => by simp only [ML]; exact mul_mem a b)
      (fun _ _ a b => by simp only [MD]; exact add_mem a b) w
section TruncMatrix
variable {K : Type u} [Field K] {ι : Type} [Fintype ι] [LinearOrder ι] {deg : ι → ℕ}
private def aG (K : Type u) [Field K] {α : Type*} (d : α → ℕ) (k : ℕ) :
    Submodule K (zG K α d) :=
  span K {x | ∃ l : List α, k ≤ l.length ∧ x = (l.map (fgcGen K d)).prod}
private abbrev ba (ι : Type) [LinearOrder ι] (deg : ι → ℕ) :=
  {p : ι × ι // p.1 < p.2 ∨ p.1 = p.2 ∧ Even (deg p.1)}
private abbrev g8 (ι : Type) [LinearOrder ι] (deg : ι → ℕ) := Unit ⊕ ι ⊕ ba ι deg
private def gv (f : ba ι deg → K) : Matrix (g8 ι deg) (g8 ι deg) K
  | .inl (), .inr (.inr p) => f p
  | _, _ => 0
private def gP (K : Type u) [Field K] {ι : Type} [LinearOrder ι] (deg : ι → ℕ) (i : ι) :
    Matrix (g8 ι deg) (g8 ι deg) K
  | .inl (), .inr (.inl j) => if j = i then 1 else 0
  | .inr (.inl j), .inr (.inr p) => (if p.1 = (j, i) then 1 else 0) +
      if p.1.1 < p.1.2 ∧ p.1 = (i, j) then (-1 : K) ^ (deg i * deg j) else 0
  | _, _ => 0
private lemma eS (i j : ι) : gP K deg i * gP K deg j =
  gv fun p => gP K deg j (.inr (.inl i)) (.inr (.inr p)) := by
  ext (⟨⟩ | _) (⟨⟩ | _ | _) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, gP, gv, M0, M1,
    A0, zero_add, ite_mul, M3, Finset.sum_const_zero, Finset.sum_ite_eq', MU, ↓reduceIte]
private noncomputable def cu (K : Type u) [Field K] {ι : Type} [Fintype ι] [LinearOrder ι]
    (deg : ι → ℕ) : zG K ι deg →ₐ[K] Matrix (g8 ι deg) (g8 ι deg) K :=
  fgcLift deg (gP K deg)
    (fun i j => by
      ext (⟨⟩ | _) (⟨⟩ | _ | p) <;> simp only [eS, Matrix.smul_apply, smul_eq_mul, gv, gP,
        M0, mul_add, mul_ite, M2]
      rcases p with ⟨⟨a, b⟩, h | ⟨e, k, hk⟩⟩
      · simp only [Prod.mk.injEq, h, true_and]
        by_cases h1 : a = i ∧ b = j
        · rcases h1 with ⟨rfl, rfl⟩; have hn : ¬(a = b ∧ b = a) := fun x => h.ne x.1
          simp only [true_and, ↓reduceIte, hn, A0, zero_add]
          rw [mul_comm (deg a), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        · by_cases h2 : a = j ∧ b = i
          · rcases h2 with ⟨rfl, rfl⟩; have hn : a ≠ b := h.ne
            simp only [true_and, ↓reduceIte, hn, hn.symm, false_and, zero_add, A0, mul_comm]
          · simp [h1, h2]
      · cases e; simp only [Prod.mk.injEq, lt_irrefl, false_and, ↓reduceIte, A0]
        by_cases h1 : a = i ∧ a = j
        · rcases h1 with ⟨rfl, rfl⟩
          simp [(Nat.even_mul.mpr (inl ⟨k, hk⟩)).neg_one_pow]
        · have h2 : ¬(a = j ∧ a = i) := fun x => h1 ⟨x.2, x.1⟩; simp [h1, h2])
    fun i ho => by
      ext (⟨⟩ | _) (⟨⟩ | _ | p) <;> simp only [eS, Matrix.zero_apply, gv, gP]
      rcases p with ⟨⟨a, b⟩, h | ⟨e, he⟩⟩
      · simp [h, show ¬ (a = i ∧ b = i) from fun ⟨x, y⟩ => h.ne (x.trans y.symm)]
      · cases e; simpa using fun e : a = i => Nat.not_even_iff_odd.mpr ho (e ▸ he)
private lemma dd (i : ι) : cu K deg (fgcGen K deg i) = gP K deg i :=
  dW _ _ _ _ i
private noncomputable def fQ (K : Type u) [Field K] {ι : Type} [Fintype ι] [LinearOrder ι]
    (deg : ι → ℕ) : zG K ι deg →ₗ[K] ba ι deg → K where
  toFun x p := cu K deg x (.inl ()) (.inr (.inr p))
  map_add' x y := by rw [MD]; rfl
  map_smul' c x := by rw [MS]; rfl
private lemma f7 (q p : ba ι deg) :
  fQ K deg (fgcGen K deg q.1.1 * fgcGen K deg q.1.2) p = if p = q then 1 else 0 := by
  change cu K deg _ _ _ = _; rw [ML, dd, dd, eS]
  rcases p with ⟨⟨x, y⟩, hp⟩; rcases q with ⟨⟨a, b⟩, h | ⟨e, _⟩⟩
  · have d : ¬(x = b ∧ y = a) := fun ⟨e1, e2⟩ => hp.elim (fun l => lt_asymm h (e1 ▸ e2 ▸ l))
      fun ⟨e3, _⟩ => h.ne (e2.symm.trans (e3.symm.trans e1))
    simp only [gv, gP, Subtype.mk.injEq, Prod.mk.injEq]; by_cases c : x = a ∧ y = b
    · rcases c with ⟨rfl, rfl⟩; simp [h, h.ne]
    · simp [c, d]
  · cases e; simp only [gv, gP, Subtype.mk.injEq, Prod.mk.injEq]
    by_cases c : x = a ∧ y = a
    · rcases c with ⟨rfl, rfl⟩; simp
    · simp [c]
private lemma dB (a : zG K ι deg) (f : ba ι deg → K) :
    let c := cu K deg a (.inl ()) (.inl ())
    cu K deg a * gv f = gv (c • f) ∧ gv f * cu K deg a = gv (c • f) :=
  have e := eK (P := fun x => (∀ r, r ≠ .inl () → cu K deg x r (.inl ()) = 0) ∧
      ∀ p s, cu K deg x (.inr (.inr p)) s =
        if s = .inr (.inr p) then cu K deg x (.inl ()) (.inl ()) else 0)
    (fun _ => by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, eq_comm])
    (fun _ => ⟨fun r h => by cases r <;> simp_all [dd, gP],
      fun _ s => by cases s <;> simp [dd, gP]⟩)
    (fun x y g d => by
      have sm (r) : (cu K deg x * cu K deg y) r (.inl ()) =
          cu K deg x r (.inl ()) * cu K deg y (.inl ()) (.inl ()) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
          d.1 _ Sum.inr_ne_inl, M0, Finset.sum_const_zero, A0]
      rw [ML]; exact ⟨fun r b => by rw [sm r, g.1 r b, M1], fun p s => by
        simp only [Matrix.mul_apply, g.2 p, ite_mul, M1, Finset.sum_ite_eq', MU, ↓reduceIte,
          d.2 p, sm (.inl ()), mul_ite, M0]⟩)
    (fun _ _ x y => ⟨fun r b => by simp only [MD, Matrix.add_apply, x.1 r b, y.1 r b, A0],
      fun p s => by rw [MD, Matrix.add_apply, x.2 p s, y.2 p s]; split_ifs <;> [rfl; exact A0 0]⟩) a
  (by
  exact ⟨by ext (⟨⟩ | _) (⟨⟩ | _ | _) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, gv, e.1 _ Sum.inr_ne_inl, M0, M1, A0, Finset.sum_const_zero,
      Pi.smul_apply, smul_eq_mul],
    by ext (⟨⟩ | _) (⟨⟩ | _ | _) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, gv, e.2,
      Sum.inr.injEq, reduceCtorEq, M0, M1, zero_add, mul_ite, Finset.sum_const_zero,
      Finset.sum_ite_eq, MU, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_comm]⟩)
private noncomputable def dJ (S : Submodule K (ba ι deg → K)) :
    Ideal (zG K ι deg) where
  carrier := {u | ∃ f ∈ S, cu K deg u = gv f}
  zero_mem' := ⟨0, zero_mem S, by rw [MZ]; ext (⟨⟩ | _) (⟨⟩ | _ | _) <;> rfl⟩
  add_mem' := fun ⟨f, hf, ef⟩ ⟨g, hg, eg⟩ => ⟨f + g, add_mem hf hg, by
    rw [MD, ef, eg]; ext (⟨⟩ | _) (⟨⟩ | _ | _) <;> simp [gv]⟩
  smul_mem' a {_} := fun ⟨f, hf, ef⟩ => ⟨_, S.smul_mem _ hf, by
    rw [smul_eq_mul, ML, ef, (dB a f).1]⟩
private lemma hP {x : zG K ι deg} (hx : x ∈ aG K deg 2) :
  x ∈ dJ (⊤ : Submodule K (ba ι deg → K)) :=
  (span_le (p := (dJ (⊤ : Submodule K (ba ι deg → K))).restrictScalars K)).mpr (by
    rintro _ ⟨_ | ⟨i, _ | ⟨j, t⟩⟩, hl, rfl⟩
    · exact (Nat.not_succ_le_zero _ hl).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hl)).elim
    · let fv (p : ba ι deg) := gP K deg j (.inr (.inl i)) (.inr (.inr p))
      have h1 : cu K deg ((i :: j :: t).map (fgcGen K deg)).prod =
          gv fv * cu K deg (t.map (fgcGen K deg)).prod := by
        simp only [List.map_cons, List.prod_cons]; rw [← MA, ML, ML, dd, dd, eS]
      exact ⟨_, Submodule.mem_top, h1.trans (dB _ fv).2⟩) hx
private lemma h9 {x : zG K ι deg} (hx : x ∈ aG K deg 3) : fQ K deg x = 0 := by
  obtain ⟨f, a, ef⟩ : x ∈ dJ (⊥ : Submodule K (ba ι deg → K)) :=
    (span_le (p := (dJ (K := K) (deg := deg) ⊥).restrictScalars K)).mpr (by
      rintro _ ⟨_ | ⟨i, _ | ⟨j, _ | ⟨k, t⟩⟩⟩, hl, rfl⟩
      any_goals (simp only [List.length_cons, List.length_nil] at hl; omega)
      refine ⟨0, (Submodule.mem_bot K).mpr rfl, ?_⟩
      simp only [List.map_cons, List.prod_cons, ML, ← MA, dd, eS]
      rw [show gv _ * gP K deg k = gv 0 by
            rw [← dd k, (dB _ _).2, dd]; change gv ((0 : K) • _) = _; simp,
        (dB _ _).2, smul_zero]) hx
  ext p; change cu K deg x _ _ = 0; rw [ef, (Submodule.mem_bot K).mp a]; rfl
private lemma g9 {R : Set (zG K ι deg)}
  (c : R ⊆ dJ (⊤ : Submodule K (ba ι deg → K))) {z : zG K ι deg}
  (hz : mkAlgHom K (fun x y => x ∈ R ∧ y = 0) z = 0) :
  fQ K deg z ∈ span K (fQ K deg '' R) :=
  let J := dJ (span K (fQ K deg '' R)); have _ : J.IsTwoSided := ⟨fun {_} a ⟨f, b, ef⟩ =>
    ⟨_, smul_mem _ _ b, by rw [ML, ef, (dB a f).2]⟩⟩
  let φ := liftAlgHom K ⟨mkₐ K J, fun {x y} (h : x ∈ R ∧ y = 0) => by
    obtain ⟨f, _, ef⟩ := c h.1; rw [h.2, MZ]; exact eq_zero_iff_mem.mpr
      ⟨f, z8 ⟨x, h.1, funext fun _ => CF (CF ef _) _⟩, ef⟩⟩
  have ⟨f, b, ef⟩ := eq_zero_iff_mem.mp
    ((RL K _ _ z).symm.trans ((congrArg φ hz).trans (MZ φ)))
  (show fQ K deg z = f from funext fun _ => CF (CF ef _) _) ▸ b
private noncomputable def fh {A : Type*} [Ring A] [Algebra K A] (R : Set A)
    [(Ideal.span R).IsTwoSided] : RingQuot (fun x y => x ∈ R ∧ y = 0) ≃ₐ[K] A ⧸ Ideal.span R :=
  let mk := mkAlgHom K fun x y : A => x ∈ R ∧ y = 0
  AlgEquiv.ofAlgHom (liftAlgHom K ⟨mkₐ K _, fun {_ _} ⟨x, y⟩ => by
      rw [y, MZ]; exact eq_zero_iff_mem.mpr (Ideal.subset_span x)⟩)
    (liftₐ _ mk <| (Ideal.span_le (I := RingHom.ker mk.toRingHom)).mpr fun _ z =>
      (mkAlgHom_rel (s := fun x y => x ∈ R ∧ y = 0) K ⟨z, rfl⟩).trans (MZ mk))
    (algHom_ext _ (AlgHom.ext (RL K _ _)))
    (RingQuot.ringQuot_ext' K _ _ (AlgHom.ext fun x => congrArg _ (RL K _ _ x)))
end TruncMatrix

open scoped Classical in
/-- Relation counts and minimality of `DefiningRel K n`. -/
theorem sln_definingRel_minimal (K : Type u) [Field K] (n : ℕ) (_hn : 2 ≤ n) :
    (DefiningRel K n).Finite ∧
    (relR2 K n).ncard = (n + 1).choose 4 ∧
    (relR3 K n).ncard = ∑ r ∈ Finset.Icc 4 n, (simplePermCount r / 2) * (n + 1).choose (r + 1) ∧
    (relR3b K n).ncard = 2 ^ (n + 1) - ∑ j ∈ Finset.range 5, (n + 1).choose j ∧
    (DefiningRel K n).ncard = (relR1 K n).ncard + (relR2 K n).ncard + (relR3 K n).ncard ∧
    (∀ R : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg),
      R.Finite → R ⊆ (↑(relIdeal K n) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) →
      Ideal.span R = relIdeal K n → (DefiningRel K n).ncard ≤ R.ncard) ∧
    (∀ R : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg),
      R ⊂ DefiningRel K n → Ideal.span R ≠ relIdeal K n) ∧
    (∀ R : Finset (FreeGradedCommAlgebra K (GenIndex n) genDeg),
      (R : Set _) ⊆ (↑(relIdeal K n) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) →
      (↑(relIdeal K n) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) ⊆ {z | mkAlgHom K
          (fun x y : FreeGradedCommAlgebra K (GenIndex n) genDeg =>
            x ∈ (R : Set _) ∧ y = 0) z = 0} →
      (DefiningRel K n).ncard ≤ R.card) :=
  let CP := ba (yX n) (@genDeg n); let w := fQ K (@genDeg n)
  have ⟨t, ht⟩ : ∃ t : ∀ k, {c : Fin k → Fin (n + 1) // StrictMono c} ≃
      (univ.powersetCard k : Finset (Finset (Fin (n + 1)))),
      ∀ k (c : {c : Fin k → Fin (n + 1) // StrictMono c}), (t k c).1 = univ.image c.1 :=
    ⟨fun k => ⟨fun c => ⟨univ.image c.1, mem_powersetCard.mpr ⟨subset_univ _,
        (CI _ c.2.injective).trans (FF k)⟩⟩,
      fun S => ⟨_, (S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2).strictMono⟩,
      fun c => SX (orderEmbOfFin_unique _ (fun i => z7 c.1 (MU i)) c.2).symm,
      fun S => SX (coe_injective (by simp only [coe_image, coe_univ, Set.image_univ,
        Finset.range_orderEmbOfFin]))⟩, fun _ _ => rfl⟩
  have jq (k) : Fintype.card {c : Fin k → Fin (n + 1) // StrictMono c} = (n + 1).choose k := by
    rw [Fintype.card_congr (t k), Fintype.card_coe, card_powersetCard, card_univ, FF]
  have jn {α : Type} {β : Type u} [Fintype α] {f : α → β} (hf : Injective f) :
      (Set.range f).ncard = Fintype.card α :=
    (Set.ncard_range_of_injective hf).trans Nat.card_eq_fintype_card
  let Ok (p : CP) := Disjoint (genInvSet p.1.1) (genInvSet p.1.2) ∧
    zK (genInvSet p.1.1 ∪ genInvSet p.1.2)
  let R1I := {p : CP // ¬ Ok p}; let C4 := {c : Fin 4 → Fin (n + 1) // StrictMono c}
  let R3I := {g : yX n // 4 ≤ g.arity ∧ g < genRev g}
  let gm (p : CP) := zF K genDeg p.1.1 * zF K genDeg p.1.2
  let bg (c : C4) (i j k : Fin 4) (a : i < j) (b : j < k) :=
    blockGen (c.1 i) (c.1 j) (c.1 k) (c.2 a) (c.2 b)
  have jg : (0 : Fin 4) < 1 := by omega
  have jh : (1 : Fin 4) < 2 := by omega
  have js : (2 : Fin 4) < 3 := by omega
  let jt (c : C4) : CP := ⟨(bg c 0 1 2 jg jh, bg c 0 2 3 (lt_trans jg jh) js),
    inl (Prod.Lex.right _ (Prod.Lex.left _ _ (List.Lex.cons (List.Lex.rel (c.2 jh)))))⟩
  let ju (c : C4) : CP := ⟨(bg c 0 1 3 jg (lt_trans jh js), bg c 1 2 3 jh js),
    inl (Prod.Lex.right _ (Prod.Lex.left _ _ (List.Lex.rel (c.2 jg))))⟩
  let f1 (p : R1I) := gm p.1
  let f2 (c : C4) := gm (jt c) - ((-1 : K) ^ (((c.1 1).1 - (c.1 0).1).choose 2 *
    ((c.1 2).1 - (c.1 1).1) * ((c.1 3).1 - (c.1 2).1))) • gm (ju c)
  let p3 (g : R3I) : CP := ⟨(g.1, genRev g.1), inl g.2.2⟩
  let f3 (g : R3I) := gm (p3 g) - (r3Sign g.1 : K) • blockChainProd K g.1
  have jD (g : yX n) {k} (hk : k ≤ g.arity - 1) :
      blockChainProd K g ∈ aG K genDeg k := z8
    ⟨(finRange _).map (zQ g),
      by simp only [List.length_map, List.length_finRange]; exact hk,
      by simp [blockChainProd, List.map_map, Function.comp_def]⟩
  have jd (c : C4) : Ok (jt c) ∧ Ok (ju c) :=
    let ⟨d1, d2, u, b, _⟩ := fs _ _ _ _ (c.2 (show (0 : Fin 4) < 1 by omega))
      (c.2 (show (1 : Fin 4) < 2 by omega)) (c.2 (show (2 : Fin 4) < 3 by omega))
    ⟨⟨d1, u.symm ▸ b⟩, ⟨d2, b⟩⟩
  let F := Sum.elim (Sum.elim f1 f2) f3; let W := Sum.elim (Sum.elim (Subtype.val : R1I → CP) jt) p3
  have hW : Injective W := by
    have ok : ∀ j, (∀ a, j ≠ .inl (.inl a)) → Ok (W j)
      | .inl (.inl a), h => (h a rfl).elim | .inl (.inr c), _ => (jd c).1
      | .inr g, _ => let ⟨d, u, _⟩ := cB g.1 g.2.1; ⟨d, u.symm ▸ dk _ _ _⟩
    rintro ((a | c) | g) ((b | d) | h) e
    · exact congrArg (Sum.inl ∘ Sum.inl) (SX e)
    · exact (a.2 (show Ok (W (.inl (.inl a))) from e.symm ▸ (jd d).1)).elim
    · exact (a.2 (show Ok (W (.inl (.inl a))) from e.symm ▸ ok (.inr h) (by simp))).elim
    · exact (b.2 (show Ok (W (.inl (.inl b))) from e ▸ (jd c).1)).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (SX (funext fun
        | 0 => congrArg (fun p : CP => p.1.1.cut 0) e
        | 1 => congrArg (fun p : CP => p.1.1.cut ⟨1, lt_of_lt_of_le Nat.one_lt_two
            (Nat.le_succ_of_le p.1.1.quot_simple.1)⟩) e
        | 2 => congrArg (fun p : CP => p.1.1.cut (last p.1.1.arity)) e
        | 3 => congrArg (fun p : CP => p.1.2.cut (last p.1.2.arity)) e))
    · have : 2 = h.1.arity := congrArg (·.1.1.arity) e; have := h.2.1; omega
    · exact (b.2 (show Ok (W (.inl (.inl b))) from e ▸ ok (.inr g) (by simp))).elim
    · have : g.1.arity = 2 := congrArg (·.1.1.arity) e; have := g.2.1; omega
    · exact congrArg Sum.inr (SX (congrArg (fun p : CP => p.1.1) e))
  have jv (p q : CP) : w (gm p) q = if q = p then 1 else 0 := by
    convert f7 (K := K) (deg := @genDeg n) p q
  have jc (i j) : w (F i) (W j) = if i = j then 1 else 0 := by
    have jw : (W j = W i) ↔ (i = j) := hW.eq_iff.trans eq_comm; rcases i with (a | c) | g
    · change w (gm a.1) (W j) = _; rw [jv]; exact if_congr jw rfl rfl
    · have ne : W j ≠ ju c := fun e => match j, e with
        | .inl (.inl b), e => b.2 (show Ok (W (.inl (.inl b))) from e.symm ▸ (jd c).2)
        | .inl (.inr _), e => (c.2 jg).ne
            ((congrArg (·.1.1.cut 0) e).symm.trans (congrArg (·.1.2.cut 0) e))
        | .inr h, e => by have : h.1.arity = 2 := congrArg (·.1.1.arity) e; have := h.2.1; omega
      change w (f2 c) (W j) = _; simp only [f2, map_sub, MS, Pi.sub_apply, Pi.smul_apply,
        jv, if_neg ne, smul_zero, sub_zero]; exact if_congr jw rfl rfl
    · have hz : w (blockChainProd K g.1) = 0 := h9 (jD g.1 (by have := g.2.1; omega))
      change w (f3 g) (W j) = _; dsimp only [f3]
      rw [map_sub, MS, hz, smul_zero, sub_zero, jv]; exact if_congr jw rfl rfl
  have jP : LinearIndependent K (w ∘ F) := Fintype.linearIndependent_iff.mpr fun f hf i => by
    have hi : (∑ j, f j • w (F j)) (W i) = 0 := CF hf (W i)
    simp only [Finset.sum_apply, Pi.smul_apply, jc, smul_eq_mul, mul_ite, M2, M0] at hi
    exact ((if_pos rfl).symm.trans
      (sum_eq_single i (fun _ _ e => if_neg e) fun h => (h (MU i)).elim).symm).trans hi
  have je : Injective F := fun i j h => of_not_not fun ne =>
    one_ne_zero (α := K) (by simpa [jc, h, ne] using (jc i j).symm)
  have jE : Set.range f1 = relR1 K n := Set.ext fun _ =>
    ⟨fun ⟨⟨⟨⟨a, b⟩, o⟩, m⟩, h⟩ => ⟨a, b, o, m, h.symm⟩,
     fun ⟨a, b, o, m, h⟩ => ⟨⟨⟨(a, b), o⟩, m⟩, h.symm⟩⟩
  have jF : Set.range f2 = relR2 K n := Set.ext fun _ =>
    ⟨fun ⟨c, h⟩ => ⟨_, _, _, _, c.2 (by omega), c.2 (by omega), c.2 (by omega), h.symm⟩,
     fun ⟨a, b, c, d, h1, h2, h3, h⟩ => ⟨⟨![a, b, c, d],
      Fin.strictMono_iff_lt_succ.mpr fun | 0 => h1 | 1 => h2 | 2 => h3⟩, h.symm⟩⟩
  have jG : Set.range f3 = relR3 K n := Set.ext fun _ =>
    ⟨fun ⟨⟨g, h⟩, e⟩ => ⟨g, h.1, h.2, e.symm⟩, fun ⟨g, a, b, e⟩ => ⟨⟨g, a, b⟩, e.symm⟩⟩
  have jx : Set.range F = DefiningRel K n := by
    simp [DefiningRel, ← jE, ← jF, ← jG, F, Set.Sum.elim_range]
  have jf : (DefiningRel K n).Finite := jx ▸ Set.finite_range F; have jH := jx ▸ jn je
  have jQ := jE ▸ jn (f := f1) fun _ _ h => Sum.inl.inj (Sum.inl.inj (je h))
  have jJ := jF ▸ jn (f := f2) fun _ _ h => Sum.inr.inj (Sum.inl.inj (je h))
  have jK := jG ▸ jn (f := f3) fun _ _ h => Sum.inr.inj (je h)
  have jA : Fintype.card R3I = ∑ r ∈ Icc 4 n, simplePermCount r / 2 * (n + 1).choose (r + 1) := by
    have c2 : #{g : yX n | ¬ 4 ≤ g.arity} = (n + 1).choose 3 := by
      rw [← jq 3, ← Fintype.card_coe]; refine Fintype.card_congr
        ⟨fun g => have h2 := (aK g.1).resolve_right (z1.mp g.2).2
          ⟨fun i => g.1.cut (i.cast (by omega)), fun _ _ h => g.1.cut_strictMono h⟩,
         fun c => ⟨blockGen (c.1 0) (c.1 1) (c.1 2) (c.2 (show (0 : Fin 3) < 1 by omega))
           (c.2 (show (1 : Fin 3) < 2 by omega)), by simp [blockGen]⟩,
         fun g => SX (by
          have h2 := (aK g.1).resolve_right (z1.mp g.2).2; conv_rhs => rw [bS g.1 h2]
          exact cP rfl (fun i : Fin 3 => match i with
            | 0 => rfl | 1 => congrArg g.1.cut (FX rfl) | 2 => congrArg g.1.cut (FX h2.symm))
            fun _ => rfl),
         fun c => SX (funext fun | 0 | 1 | 2 => rfl)⟩
    have jm : 2 * Fintype.card R3I = #{g : yX n | 4 ≤ g.arity} := by
      rw [two_mul, Fintype.card_subtype, ← card_filter_add_card_filter_not (s := {g | 4 ≤ g.arity})
        (fun g : yX n => g < genRev g), filter_filter]; congr 1
      exact card_nbij' genRev genRev
        (fun g h => let ⟨r, l⟩ := (z1.mp h).2
          z1.mpr ⟨z1.mpr ⟨MU _, r⟩, (cw r).symm ▸ l.not_gt⟩)
        (fun g h => by
          obtain ⟨jT, nl⟩ := z1.mp h; have r := (z1.mp jT).2; refine z1.mpr ⟨MU _, r, ?_⟩; rw [cw r]
          exact (LG fun e => (cB g r).1.ne
            (aD g).ne_empty (congrArg genInvSet e.symm)).resolve_right nl)
        (fun _ h => cw (z1.mp h).2.1)
        fun _ h => cw (z1.mp (z1.mp h).1).2
    have ev (r) (hr : 4 ≤ r) : 2 * (simplePermCount r / 2) = simplePermCount r :=
      Nat.mul_div_cancel' <| by
        let lt (σ : Perm (Fin r)) := List.ofFn σ < List.ofFn (permRev σ)
        change 2 ∣ #{σ | IsSimplePerm σ}
        rw [← card_filter_add_card_filter_not lt, show #{σ ∈ {σ | IsSimplePerm σ} | ¬ lt σ} =
          #{σ ∈ {σ | IsSimplePerm σ} | lt σ} from card_nbij' permRev permRev
            (fun σ h => by
              obtain ⟨s, nl⟩ := z1.mp h; refine z1.mpr ⟨z1.mpr ⟨MU _, aH (z1.mp s).2⟩, ?_⟩
              dsimp only [lt]; rw [c6]; exact (LG fun e => dP (by omega) σ
                (EX (CF (List.ofFn_injective e)))).resolve_right nl)
            (fun σ h => by
              obtain ⟨s, l⟩ := z1.mp h; refine z1.mpr ⟨z1.mpr ⟨MU _, aH (z1.mp s).2⟩, ?_⟩
              dsimp only [lt]; rw [c6]; exact l.not_gt)
            (fun σ _ => c6 σ) fun σ _ => c6 σ]; exact ⟨_, (two_mul _).symm⟩
    have jp := card_filter_add_card_filter_not (s := (univ : Finset (yX n))) (4 ≤ ·.arity)
    rw [card_univ, card_genIndex, c2, ← jm, show ∑ r ∈ Icc 4 n, simplePermCount r *
      (n + 1).choose (r + 1) = 2 * ∑ r ∈ Icc 4 n, simplePermCount r / 2 * (n + 1).choose (r + 1) by
        rw [FM]; exact sum_congr rfl fun r h => by
          rw [← MA, ev r (mem_Icc.mp h).1]] at jp; omega
  have jB : (relR3b K n).ncard = 2 ^ (n + 1) - ∑ j ∈ range 5, (n + 1).choose j := by
    let jy (x) := (univ.filter fun p : CP => w x p ≠ 0).biUnion fun p => univ.image p.1.1.cut
    have ht {r} (hr : 4 ≤ r) (c : Fin (r + 1) → Fin (n + 1)) (hc : StrictMono c) (s : K)
        (a b d : yX n) : jy (zF K genDeg (oscGen hr c hc) *
          zF K genDeg (genRev (oscGen hr c hc)) -
          s • (zF K genDeg a * (zF K genDeg b * zF K genDeg d))) = (t _ ⟨c, hc⟩).1 := by
      let q : CP := ⟨(_, _), inl (cC hr c hc)⟩
      have hw : zF K genDeg a * (zF K genDeg b * zF K genDeg d) ∈
          aG K genDeg 3 := subset_span ⟨[a, b, d], le_rfl, by simp⟩
      have jC : w (gm q - s • (zF K genDeg a * (zF K genDeg b * zF K genDeg d))) =
          w (gm q) := by rw [map_sub, MS, h9 hw, smul_zero, sub_zero]
      dsimp only [jy]; change ((univ.filter fun p : CP => w (gm q - _) p ≠ 0).biUnion _) = _
      rw [jC, show (univ.filter fun p : CP => w (gm q) p ≠ 0) = {q} by
        ext p; rw [mem_filter, and_iff_right (MU p), mem_singleton]
        change fQ K genDeg (zF K genDeg q.1.1 * zF K genDeg q.1.2) p ≠ 0 ↔ p = q
        rw [f7]; exact ⟨fun h => of_not_not fun e => h (if_neg e),
          fun e => (if_pos e).symm ▸ one_ne_zero⟩, singleton_biUnion]
      exact (ht (r + 1) ⟨c, hc⟩).symm
    rw [show (relR3b K n).ncard = #{S : Finset (Fin (n + 1)) | 5 ≤ #S} by
      rw [← Set.ncard_coe_finset]; refine Set.ncard_congr (fun x _ => jy x) (fun _ h => ?_)
        (fun _ _ x y e => ?_) fun S h => ?_
      · rcases h with ⟨c, hc, rfl⟩ | ⟨_, c, hc, rfl⟩ <;>
          simp [MA, ht, (mem_powersetCard.mp (t _ ⟨c, hc⟩).2).2]
      · rcases x with ⟨c, hc, rfl⟩ | ⟨m, c, hc, rfl⟩ <;>
          rcases y with ⟨d, hd, rfl⟩ | ⟨k, d, hd, rfl⟩ <;> simp only [MA, ht] at e <;>
          have := ((mem_powersetCard.mp (t _ ⟨c, hc⟩).2).2.symm.trans (congrArg card e)).trans
            (mem_powersetCard.mp (t _ ⟨d, hd⟩).2).2
        any_goals omega
        · obtain rfl : c = d := congrArg Subtype.val ((t 5).injective (SX e)); rfl
        · obtain rfl : m = k := by omega
          obtain rfl : c = d := congrArg Subtype.val ((t _).injective (SX e)); rfl
      · have h5 : 5 ≤ #S := (z1.mp h).2
        let mk {k} (hk : #S = k) := (t k).symm ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hk⟩⟩
        exact if e : #S = 5 then ⟨_, inl ⟨(mk e).1, (mk e).2, rfl⟩, by simp [MA, ht, mk]⟩
          else ⟨_, inr ⟨#S - 6, (mk (by omega)).1, (mk (by omega)).2, rfl⟩, by simp [ht, mk]⟩]
    have jp := card_filter_add_card_filter_not (s :=
      (univ : Finset (Finset (Fin (n + 1))))) (5 ≤ #·)
    have jR : (univ.filter fun S : Finset (Fin (n + 1)) => ¬ 5 ≤ #S) =
        (range 5).biUnion fun k => univ.powersetCard k := by ext; simp
    rw [card_univ, Fintype.card_finset, FF, jR, card_biUnion fun _ _ _ _ ne => DL.mpr fun _ a b =>
        ne ((mem_powersetCard.mp a).2.symm.trans (mem_powersetCard.mp b).2)] at jp
    simp [card_powersetCard] at jp; omega
  have jz : fgcWord K (@genDeg n) 2 ≤ aG K genDeg 2 := span_mono fun _ ⟨l, h, e⟩ => ⟨l, h.ge, e⟩
  have jS : relIdeal K n ≤ dJ ⊤ := Ideal.span_le.mpr fun _ hx => hP <| by
    rcases hx with (⟨a, b, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) | ⟨g, hr, _, rfl⟩
    · exact jz (d7 a b)
    · exact jz (sub_mem (d7 _ _) (smul_mem _ _ (d7 _ _)))
    · exact sub_mem (jz (d7 _ _)) (smul_mem _ _ (jD g (by omega)))
  have jN (R : Finset (zG K (yX n) genDeg))
      (hRs : ∀ x ∈ R, x ∈ relIdeal K n) (hRg : (relIdeal K n : Set _) ⊆ {z | mkAlgHom K (fun x y =>
          x ∈ (R : Set (zG K (yX n) genDeg)) ∧ y = 0) z = 0}) :
      (DefiningRel K n).ncard ≤ #R := by
    let Ri : Finset (CP → K) := R.image w; rw [jH, ← finrank_span_eq_card jP]
    have jj : span K (Set.range (w ∘ F)) ≤ span K (Ri : Set (CP → K)) := by
      rw [show (Ri : Set (CP → K)) = w '' (R : Set _) from coe_image]
      refine span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      exact g9 (fun y x => jS (hRs y x)) (hRg (Ideal.subset_span (jx ▸ ⟨i, rfl⟩)))
    exact (finrank_mono jj).trans ((finrank_span_finset_le_card Ri).trans card_image_le)
  have jr (R : Set (zG K (yX n) genDeg)) (hRf : R.Finite)
      (_ : R ⊆ relIdeal K n) (jj : Ideal.span R = relIdeal K n) :
      (DefiningRel K n).ncard ≤ R.ncard := by
    have jU : (Ideal.span R).IsTwoSided := jj ▸ inferInstance; have _ : (Ideal.span (hRf.toFinset :
      Set (zG K (yX n) genDeg))).IsTwoSided := by
      rwa [hRf.coe_toFinset]
    rw [← hRf.coe_toFinset, Set.ncard_coe_finset]
    exact jN hRf.toFinset (fun _ hx => jj ▸ Ideal.subset_span (hRf.mem_toFinset.mp hx))
      fun _ z =>
      let Rt : Set (zG K (yX n) genDeg) := hRf.toFinset
      (fh (K := K) Rt).injective ((RL K _ _ _).trans
        ((eq_zero_iff_mem.mpr (show _ ∈ Ideal.span Rt by
          rwa [show Rt = R from hRf.coe_toFinset, jj])).trans (MZ _).symm))
  ⟨jf, jJ.trans (jq 4), jK.trans jA, jB,
    by rw [jH, jQ, jJ, jK, Fintype.card_sum, Fintype.card_sum], jr,
    fun R s p => (jr R (jf.subset s.1) (s.1.trans Ideal.subset_span) p).not_gt
      (Set.ncard_lt_ncard s jf), fun R hRs => jN R fun _ x => hRs (mem_coe.mpr x)⟩
def IsMinQuadraticGradedComm (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    (Adeg : ℕ → Submodule K A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (deg : ι → ℕ) (R : Set (FreeGradedCommAlgebra K ι deg))
    (e : GradedAlgEquiv K (fun p => map
      (mkAlgHom K (fun x y => x ∈ R ∧ y = 0)).toLinearMap (fgcDeg K deg p)) Adeg),
    (∀ i, 1 ≤ deg i) ∧ R ⊆ (fgcWord K deg 2 : Set _) ∧
    let Aplus : Submodule K A := ⨆ p ∈ {q : ℕ | 1 ≤ q}, Adeg p
    let Asq : Submodule K A := span K {z | ∃ x ∈ Aplus, ∃ y ∈ Aplus, z = x * y}
    LinearIndependent K fun i : ι =>
      Asq.mkQ (e.toAlgEquiv (mkAlgHom K (fun x y => x ∈ R ∧ y = 0) (fgcGen K deg i)))
private lemma fR {K : Type u} [Field K] {A B : Type u} [Ring A] [Algebra K A] [Ring B]
  [Algebra K B] {Ad : ℕ → Submodule K A} {Bd : ℕ → Submodule K B} (jc : GradedAlgEquiv K Ad Bd) :
  IsMinQuadraticGradedComm K Ad ↔ IsMinQuadraticGradedComm K Bd :=
  have r {X Y : Type u} [Ring X] [Algebra K X] [Ring Y] [Algebra K Y] {Xd : ℕ → Submodule K X}
      {Yd : ℕ → Submodule K Y} (f : GradedAlgEquiv K Xd Yd) :
      IsMinQuadraticGradedComm K Xd → IsMinQuadraticGradedComm K Yd := by
    rintro ⟨ι, hι, deg, R, e, b, w, k⟩
    refine ⟨ι, hι, deg, R, ⟨e.1.trans f.1, fun p a => (e.2 p a).trans (f.2 p _)⟩, b, w,
      Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp k c ?_⟩
    set Xp : Submodule K X := ⨆ p ∈ {q | 1 ≤ q}, Xd p
    set Yp : Submodule K Y := ⨆ p ∈ {q | 1 ≤ q}, Yd p
    set Xsq := span K {z : X | ∃ x ∈ Xp, ∃ y ∈ Xp, z = x * y}
    set Ysq := span K {z : Y | ∃ x ∈ Yp, ∃ y ∈ Yp, z = x * y}
    have g : Yp ≤ Xp.comap f.1.symm.toLinearMap := iSup₂_le fun p g _ z =>
      mem_iSup_of_mem p <| mem_iSup_of_mem g <| (f.2 p _).mpr (by simpa using z)
    have j : Ysq ≤ Xsq.comap f.1.symm.toLinearMap := span_le.mpr <| by
      rintro _ ⟨u, hu, v, hv, rfl⟩; exact z8 ⟨_, g hu, _, g hv, ML f.1.symm u v⟩
    have s : ∑ i, c i • f.1 (e.1 (mkAlgHom K _ (zF K deg i))) ∈ Ysq :=
      (Quotient.mk_eq_zero Ysq).mp (by change Ysq.mkQ _ = 0; simp only [map_sum, MS]; exact hc)
    have d : f.1.symm (∑ i, c i • f.1 (e.1 (mkAlgHom K _ (zF K deg i)))) ∈ Xsq := j s
    simp only [map_sum, MS, AlgEquiv.symm_apply_apply] at d
    have t : Xsq.mkQ _ = 0 := (Quotient.mk_eq_zero Xsq).mpr d; simpa only [map_sum, MS] using t
  ⟨r jc, r ⟨jc.1.symm, fun p _ =>
    ⟨fun h => (jc.2 p _).mpr (by simpa), fun h => by simpa using (jc.2 p _).mp h⟩⟩⟩
private lemma dr {n : ℕ} {π : Perm (Fin n)} (h : (permInvSet π).Nonempty) :
  ∃ p ∈ permInvSet π, p.1.1.1 + 1 = p.1.2.1 := by
  obtain ⟨p, a, b⟩ := (yU π).exists_min_image (fun q => q.1.2.1 - q.1.1.1) h
  refine ⟨p, a, of_not_not fun ne => ?_⟩; have : p.1.1.1 + 1 < p.1.2.1 := by have := p.2; omega
  rcases (a6 π).2 p.1.1 ⟨p.1.1.1 + 1, lt_trans this p.1.2.2⟩ p.1.2
    (mk_lt_mk.mpr (lt_succ_self _)) (mk_lt_mk.mpr this) a with m | m <;>
    have := b _ m <;> simp only [aY] at this <;> omega
private lemma gc (K : Type u) [Field K] {ι : Type} [Fintype ι] [LinearOrder ι]
  (deg : ι → ℕ) {u : zG K ι deg} (hu : u ∈ fgcWord K deg 2) :
  ∑ p : ba ι deg, fQ K deg u p • (fgcGen K deg p.1.1 * fgcGen K deg p.1.2) = u :=
  let e (f : ba ι deg → K) := ∑ p : ba ι deg, f p • (zF K deg p.1.1 * zF K deg p.1.2)
  have d (q : ba ι deg) : e (fQ K deg (zF K deg q.1.1 * zF K deg q.1.2)) =
      zF K deg q.1.1 * zF K deg q.1.2 := by simp [e, f7]
  span_induction
    (by rintro _ ⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩, hl, rfl⟩
        any_goals simp at hl
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, M2]
        rcases lt_trichotomy a b with h | rfl | h
        · exact d ⟨(a, b), inl h⟩
        · exact (Nat.even_or_odd (deg a)).elim (fun v => d ⟨(a, a), inr ⟨rfl, v⟩⟩)
            fun o => by simp [en deg a o]
        · rw [dV deg a b, MS]
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum]
          exact congrArg _ (d ⟨(b, a), inl h⟩))
    (by simp)
    (fun _ _ _ _ a b => by
      conv_rhs => rw [← a, ← b]
      simp only [MD, Pi.add_apply, add_smul, SA])
    (fun c _ _ a => by
      conv_rhs => rw [← a]
      simp only [MS, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]) hu
private lemma et {K : Type u} [Field K] {n : ℕ} {ι : Type} {deg : ι → ℕ}
  (φ : zG K ι deg →ₐ[K] zI K n)
  (jc : ∀ {v}, v ∈ aG K deg 1 → φ v 1 = 0)
  {w : zG K ι deg} (hw : w ∈ aG K deg 2) :
  (∀ g, φ w (genPerm g) = 0) ∧
    ∀ {π}, φ w π ≠ 0 → 2 ≤ #{p ∈ permInvSet π | p.1.1.1 + 1 = p.1.2.1} := by
  classical
  exact span_induction
    (by rintro _ ⟨l, hl, rfl⟩
        rcases l with _ | ⟨i, _ | ⟨j, t⟩⟩
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · have s := jc (z8 ⟨[i], le_rfl, (M2 (zF K deg i)).symm⟩)
          have b0 := jc (z8 ⟨j :: t, Nat.succ_pos _, rfl⟩); let tl := ((j :: t).map (zF K deg)).prod
          have e : φ (((i :: j :: t).map (zF K deg)).prod) = φ (zF K deg i) * φ tl :=
            ML φ (zF K deg i) tl
          exact ⟨fun g => (CF e _).trans (fN s b0 g), fun {π} nz => of_not_not
            fun lt => ((CF e π).symm.trans_ne nz) <| cZ fun {σ τ} d u x y => by
              obtain ⟨p, m1, d1⟩ := dr (f6 fun r : σ = 1 => x (r.symm ▸ s))
              obtain ⟨q, m2, d2⟩ := dr (f6 fun r : τ = 1 => y (r.symm ▸ b0))
              have k : p ≠ q := fun r => DL.mp d m1 (r ▸ m2)
              have mp : p ∈ permInvSet π := u ▸ zH _ m1; have mq : q ∈ permInvSet π := u ▸ zE _ m2
              have f := card_le_card (t := (yU π).filter fun r => r.1.1.1 + 1 = r.1.2.1)
                (insert_subset_iff.mpr ⟨z1.mpr ⟨mp, d1⟩,
                  singleton_subset_iff.mpr (z1.mpr ⟨mq, d2⟩)⟩)
              rw [card_pair k] at f; exact lt f⟩)
    ⟨fun _ => by rw [MZ]; rfl, fun h => (h (by rw [MZ]; rfl)).elim⟩
    (fun u v _ _ a b => ⟨fun g => by rw [MD]; exact show φ u _ + φ v _ = 0 by rw [a.1, b.1, A0],
      fun {π} h => if h1 : φ u π = 0 then b.2 fun h2 =>
        h (by rw [MD]; exact show φ u π + φ v π = 0 by rw [h1, h2, A0]) else a.2 h1⟩)
    (fun c u _ a => ⟨fun g => by rw [MS]; exact show c * φ u _ = 0 by rw [a.1, M0],
      fun {π} h => a.2 fun z => h (by rw [MS]; exact show c * φ u π = 0 by rw [z, M0])⟩) hw
private lemma f8 {K : Type u} [Field K] {ι : Type} {deg : ι → ℕ} {a b c : ℕ} (h : c ≤ a + b)
  {u v : zG K ι deg} (hu : u ∈ aG K deg a)
  (hv : v ∈ aG K deg b) : u * v ∈ aG K deg c := by
  let Wc := aG K deg c; refine span_induction (hx := hu) (p := fun x _ => x * v ∈ Wc) ?_
    (by rw [M1]; exact Wc.zero_mem)
    (fun _ _ _ _ x y => by rw [add_mul]; exact Wc.add_mem x y)
    (fun r _ _ x => by rw [smul_mul_assoc]; exact Wc.smul_mem r x)
  rintro _ ⟨la, d, rfl⟩
  refine span_induction (hx := hv) (p := fun y _ => (la.map (zF K deg)).prod * y ∈ Wc) ?_
    (by rw [M0]; exact Wc.zero_mem)
    (fun _ _ _ _ x y => by rw [mul_add]; exact Wc.add_mem x y)
    (fun r _ _ x => by rw [mul_smul_comm]; exact Wc.smul_mem r x)
  rintro _ ⟨lb, e, rfl⟩; exact subset_span ⟨la ++ lb, by rw [List.length_append]; omega,
    by rw [List.map_append, List.prod_append]⟩
private lemma hH {K : Type u} [Field K] {ι : Type} {deg : ι → ℕ}
  (z : zG K ι deg) : z ∈ aG K deg 0 :=
  let S0 : Set (zG K ι deg) := {x | ∃ l : List ι, 0 ≤ l.length ∧ x = (l.map (zF K deg)).prod}
  let W0 : Submodule K (zG K ι deg) := span K S0
  have e (i : ι) : zF K deg i ∈ W0 :=
    have d : zF K deg i = ([i].map (zF K deg)).prod := (M2 (zF K deg i)).symm
    z8 (s := S0) ⟨[i], Nat.zero_le 1, d⟩
  have f (c : K) : algebraMap K (zG K ι deg) c ∈ W0 := by
    have d : (1 : zG K ι deg) ∈ W0 := z8 (s := S0) ⟨[], le_rfl, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]; exact W0.smul_mem c d
  eK (P := fun x => x ∈ W0) f e
    (fun _ _ a b => f8 (a := 0) (b := 0) (c := 0) (Nat.zero_le 0) a b)
    (fun _ _ a b => W0.add_mem a b) z
private lemma gw {K : Type u} [Field K] {ι : Type} {deg : ι → ℕ}
  (z : zG K ι deg) :
  ∃ c : K, ∃ u ∈ fgcWord K deg 1, ∃ w ∈ aG K deg 2,
    z = algebraMap K (zG K ι deg) c + (u + w) :=
  have h : z ∈ aG K deg 0 := hH z; let W1 := fgcWord K deg 1; let W2 := aG K deg 2
  let S1 : Set (zG K ι deg) := {x | ∃ l : List ι, l.length = 1 ∧ x = (l.map (zF K deg)).prod}
  let S2 : Set (zG K ι deg) := {x | ∃ l : List ι, 2 ≤ l.length ∧ x = (l.map (zF K deg)).prod}
  span_induction (hx := h)
    (by rintro _ ⟨l, _, rfl⟩; rcases l with _ | ⟨i, _ | ⟨j, t⟩⟩
        · exact ⟨1, 0, W1.zero_mem, 0, W2.zero_mem, (by rw [map_one, A0, A0]; rfl)⟩
        · exact ⟨0, zF K deg i, z8 (s := S1) ⟨[i], rfl, (M2 (zF K deg i)).symm⟩, 0, W2.zero_mem,
            (by rw [MZ, zero_add, A0]; exact M2 (zF K deg i))⟩
        · exact ⟨0, 0, W1.zero_mem, ((i :: j :: t).map (zF K deg)).prod,
            z8 (s := S2) ⟨i :: j :: t, Nat.succ_le_succ (Nat.succ_pos _), rfl⟩,
            (by rw [MZ, zero_add, zero_add])⟩)
    ⟨0, 0, W1.zero_mem, 0, W2.zero_mem, by rw [MZ, A0, A0]⟩
    (fun _ _ _ _ ⟨c1, u1, b, w1, d, e1⟩ ⟨c2, u2, f, w2, g, e2⟩ =>
      ⟨c1 + c2, u1 + u2, W1.add_mem b f, w1 + w2, W2.add_mem d g,
        by rw [e1, e2, MD, add_add_add_comm, add_add_add_comm u1 w1 u2 w2]⟩)
    (fun a _ _ ⟨c, u, k, w, p, e⟩ => ⟨a * c, a • u, W1.smul_mem a k, a • w, W2.smul_mem a p, by
      rw [e, smul_add, smul_add, ML, Algebra.smul_def a (algebraMap K (zG K ι deg) c)]⟩)
private lemma gx {K : Type u} [Field K] {ι : Type} [Finite ι] [LinearOrder ι]
  {deg : ι → ℕ} {R : Set (zG K ι deg)} (hR : R ⊆ fgcWord K deg 2)
  {q s v3 : zG K ι deg} (t : q ∈ fgcWord K deg 1)
  (w : s ∈ fgcWord K deg 1) (z : v3 ∈ aG K deg 3)
  (hz : mkAlgHom K (fun x y => x ∈ R ∧ y = 0) (q * s - v3) = 0) :
  mkAlgHom K (fun x y => x ∈ R ∧ y = 0) (q * s) = 0 := by
  cases nonempty_fintype ι
  have j : fgcWord K deg 2 ≤ aG K deg 2 := span_mono (by rintro _ ⟨l, h, x⟩; exact ⟨l, h.ge, x⟩)
  have k := g9 (fun _ r => hP (j (hR r))) hz; rw [map_sub, h9 z, sub_zero] at k
  let f (g : ba ι deg → K) := ∑ p, g p • (zF K deg p.1.1 * zF K deg p.1.2)
  have d : q * s ∈ fgcWord K deg 2 := eM (fun _ _ a b => by rw [List.length_append, a, b]) t w
  rw [← gc K deg d]; exact span_induction (hx := k) (p := fun g _ => mkAlgHom K _ (f g) = 0)
    (by rintro _ ⟨r, e, rfl⟩
        change mkAlgHom K _ (∑ p, _) = 0; rw [gc K deg (hR e)]
        exact (mkAlgHom_rel K ⟨e, rfl⟩).trans (MZ _))
    (by simp only [f, Pi.zero_apply, zero_smul, sum_const_zero, MZ])
    (fun _ _ _ _ a b => by
      simp only [f, Pi.add_apply, add_smul, SA, MD] at a b ⊢; rw [a, b, A0])
    (fun c _ _ a => by
      simp only [f, Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, MS] at a ⊢; rw [a, smul_zero])
private lemma fS {K : Type u} [Field K] {n : ℕ} (o4 : yX n) (hr : o4.arity = 4)
  (je : (o4.cut (last o4.arity)).1 = 4) {p1 p2 q1 q2 : zI K n}
  (e1 : p1 + q1 = permBasis K (genPerm o4)) (e2 : p2 + q2 = permBasis K (genPerm (genRev o4)))
  (hk : p1 * p2 = 0)
  (jc : (∀ g, q1 (genPerm g) = 0) ∧ ∀ {π}, q1 π ≠ 0 →
    2 ≤ #{p ∈ permInvSet π | p.1.1.1 + 1 = p.1.2.1})
  (jd : (∀ g, q2 (genPerm g) = 0) ∧ ∀ {π}, q2 π ≠ 0 →
    2 ≤ #{p ∈ permInvSet π | p.1.1.1 + 1 = p.1.2.1}) : False := by
  classical
  obtain ⟨f, e, _⟩ := cB o4 hr.ge; obtain ⟨wK, c⟩ := bq (dk o4.cut 0 o4.arity)
  have j : zB K (genPerm o4) * zB K (genPerm (genRev o4)) = (r3Sign o4 : K) • zB K wK := by
    rw [permBasis_mul_eq _ _ wK (by simpa [a4])
      (by simpa [a4] using e.trans c.symm)]; simp [a4, r3Sign]
  have t {g g' τ} (d : Disjoint (genInvSet g) (genInvSet g'))
      (u : genInvSet g ∪ genInvSet g' = permInvSet wK)
      (h1 : Disjoint (genInvSet g) (permInvSet τ))
      (h2 : genInvSet g ∪ permInvSet τ = permInvSet wK) : τ = genPerm g' :=
    ak n (by rw [← union_sdiff_cancel_left h1, h2, ← u, union_sdiff_cancel_left d, a4])
  have z1 : (zB K (genPerm o4) * q2) wK = 0 := cZ fun d u x y =>
    y (t f (e.trans c.symm) (a4 o4 ▸ (of_not_not fun ne => x (if_neg ne)) ▸
      d) (a4 o4 ▸ (of_not_not fun ne => x (if_neg ne)) ▸ u) ▸ jd.1 _)
  have z2 : (q1 * zB K (genPerm (genRev o4))) wK = 0 := cZ fun {σ τ} d u x y => by
    obtain rfl : τ = genPerm (genRev o4) := of_not_not fun ne => y (if_neg ne)
    rw [a4] at d u; exact x (t f.symm ((union_comm _ _).trans (e.trans c.symm)) d.symm
      ((union_comm _ _).trans u) ▸ jc.1 _)
  have z3 : (q1 * q2) wK = 0 := cZ fun {σ τ} d u x y => by
    let h (π : Perm (Fin n)) := #{p ∈ permInvSet π | p.1.1.1 + 1 = p.1.2.1}
    have h3 : h wK ≤ 3 := by
      let S := (permInvSet wK).filter fun r => r.1.1.1 + 1 = r.1.2.1
      refine (card_le_card_of_injOn (s := S) (t := range 3) (fun p => p.1.1.1) (fun p hp => ?_)
        fun x a y b (r : x.1.1.1 = y.1.1.1) => SX (PX (FX r) (FX (by
          have := (mem_filter.mp (mem_coe.mp a)).2
          have := (mem_filter.mp (mem_coe.mp b)).2; omega)))).trans (by simp)
      obtain ⟨q, hs⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨_, _, _, _, _, _, _, b⟩ := mem_filter.mp (c ▸ q)
      have : p.1.2.1 < 4 := je ▸ b; exact mem_coe.mpr (mem_range.mpr (show p.1.1.1 < 3 by omega))
    have hu : h σ + h τ = h wK := by
      simp only [h, ← CU (d.mono (filter_subset _ _) (filter_subset _ _)), ← filter_union, u]
    have : 2 ≤ h σ := jc.2 x; have : 2 ≤ h τ := jd.2 y; omega
  have w : (r3Sign o4 : K) • zB K wK = (p1 + q1) * (p2 + q2) := by rw [e1, e2, j]
  rw [add_mul, mul_add, mul_add, hk, zero_add, eq_sub_of_add_eq e1, eq_sub_of_add_eq e2,
    sub_mul, mul_sub] at w
  have z : (r3Sign o4 : K) * (if wK = wK then (1 : K) else 0) =
      ((zB K (genPerm o4) * q2) wK - (q1 * q2) wK) +
      (((q1 * zB K (genPerm (genRev o4))) wK - (q1 * q2) wK) + (q1 * q2) wK) :=
    CF w wK
  rw [if_pos rfl, M2, z1, z2, z3] at z
  exact gC (K := K) (genInvSet o4) (genInvSet (genRev o4)) (z.trans (by ring))
private lemma gp (K : Type u) [Field K] {n : ℕ} (jv : 3 < n) {ι : Type} [Finite ι]
  [LinearOrder ι] {deg : ι → ℕ} {R : Set (zG K ι deg)}
  (f : RingQuot (fun x y : zG K ι deg => x ∈ R ∧ y = 0) ≃ₐ[K]
    zI K n)
  (ju : ∀ i, f (mkAlgHom K _ (fgcGen K deg i)) 1 = 0)
  (hR : R ⊆ fgcWord K deg 2) : False := by
    let rR (x y : zG K ι deg) := x ∈ R ∧ y = 0
    let φ := f.toAlgHom.comp (mkAlgHom K rR); have j {v} (hv : v ∈ aG K deg 1) : φ v 1 = 0 :=
      span_induction (hx := hv) (p := fun v _ => φ v 1 = 0)
        (by rintro _ ⟨l, hl, rfl⟩; rcases l with _ | ⟨i, tl⟩; · exact absurd hl (by simp)
            exact (CF (ML φ (zF K deg i) (tl.map (zF K deg)).prod) 1).trans
              (h8 _ (ju i)))
        (by rw [MZ]; rfl)
        (fun u w _ _ a b => by rw [MD]; exact show φ u 1 + φ w 1 = 0 by rw [a, b, A0])
        (fun c u _ a => by rw [MS]; exact show c * φ u 1 = 0 by rw [a, M0])
    have r {a b} (h : a ≤ b) : aG K deg b ≤ aG K deg a :=
      span_mono (by rintro _ ⟨l, hl, x⟩; exact ⟨l, h.trans hl, x⟩)
    have w1 : fgcWord K deg 1 ≤ aG K deg 1 := span_mono (by rintro _ ⟨l, h, x⟩; exact ⟨l, h.ge, x⟩)
    have lf {x} (hx : x 1 = 0) : ∃ u ∈ fgcWord K deg 1, ∃ w ∈ aG K deg 2, φ u + φ w = x := by
      obtain ⟨y, rfl⟩ := f.surjective x; obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K _ y
      obtain ⟨c, u, hu, w, hw, rfl⟩ := gw z; have jf : c = 0 := by
        have h1 : (φ (algebraMap K _ c + (u + w))) 1 = 0 := hx; rw [MD, MD, AlgHom.commutes] at h1
        change c * (if (1 : Perm (Fin n)) = 1 then 1 else 0) + (φ u 1 + φ w 1) = 0 at h1
        rwa [if_pos rfl, M2, j (w1 hu), j (r one_le_two hw), A0, A0] at h1
      exact ⟨u, hu, w, hw, by
        change φ u + φ w = φ (algebraMap K _ c + (u + w)); rw [jf, MZ, zero_add, MD]⟩
    let d : yX n := oscGen (le_refl 4) (fun i : Fin 5 => ⟨i.1, by omega⟩) fun _ _ h => h
    have k (g : yX n) : zB K (genPerm g) 1 = 0 := if_neg (gM g).symm
    obtain ⟨u1, s, w1', q, e1⟩ := lf (k d); obtain ⟨u2, jc, w2', e, e2⟩ := lf (k (genRev d))
    obtain ⟨jq, jd, _⟩ := cB d (le_refl 4); obtain ⟨wK, je⟩ := bq (dk d.cut 0 4)
    have jg : zB K (genPerm d) * zB K (genPerm (genRev d)) = (r3Sign d : K) • zB K wK := by
      rw [permBasis_mul_eq _ _ wK
        (by rw [a4, a4]; exact jq)
        (by rw [a4, a4]; exact jd.trans je.symm), a4, a4]; rfl
    have lv (t : Fin 3) :
        ∃ v ∈ aG K deg 1, φ v = zB K (genPerm (zQ d ⟨t.1, t.2⟩)) :=
      let ⟨u, hu, w, hw, h⟩ := lf (k (zQ d ⟨t.1, t.2⟩))
      ⟨u + w, (aG K deg 1).add_mem (w1 hu) (r one_le_two hw), by rwa [MD]⟩
    obtain ⟨v0, jr, ev0⟩ := lv 0; obtain ⟨v1, js, ev1⟩ := lv 1; obtain ⟨v2, jt, ev2⟩ := lv 2
    let v3 := (r3Sign d : K) • (v0 * v1 * v2) - (u1 * w2' + w1' * u2 + w1' * w2')
    let W3 := aG K deg 3; have jh : v3 ∈ W3 := W3.sub_mem
      (W3.smul_mem _ (f8 (a := 2) (b := 1) (c := 3) (by omega)
        (f8 (a := 1) (b := 1) (c := 2) (by omega) jr js) jt))
      (W3.add_mem (W3.add_mem (f8 (a := 1) (b := 2) (c := 3) (by omega) (w1 s) e)
        (f8 (a := 2) (b := 1) (c := 3) (by omega) q (w1 jc)))
        (f8 (a := 2) (b := 2) (c := 3) (by omega) q e))
    have jj : (r3Sign d : K) • permBasis K wK = φ ((r3Sign d : K) • (v0 * v1 * v2)) := by
      have jm : finRange (d.arity - 1) =
          [⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,
           ⟨2, lt_succ_self 2⟩] := rfl
      rw [← fJ d (le_refl 4) wK (je.trans jd.symm), jm, MS, ML, ML]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, M2]
      rw [ev0, ev1, ev2, MA]; rfl
    have jn : φ (u1 * u2 - v3) = 0 := by
      have he : φ ((r3Sign d : K) • (v0 * v1 * v2)) =
          φ (u1 * u2) + φ (u1 * w2' + w1' * u2 + w1' * w2') := by
        rw [← jj, ← jg, ← e1, ← e2, add_mul, mul_add, mul_add, MD, MD, ML,
          ML, ML, ML, add_assoc, add_assoc]
      dsimp only [v3]; rw [map_sub, map_sub, he, add_sub_cancel_right, sub_self]
    have jp := gx hR s jc jh (f.injective (jn.trans (MZ f).symm))
    have hk : φ u1 * φ u2 = 0 := (ML φ u1 u2).symm.trans ((congrArg f jp).trans (MZ f))
    exact fS d rfl rfl e1 e2 hk (et φ j q)
      (et φ j e)
/-- Minimal quadraticity dichotomy: `n <= 3`. -/
theorem sln_isQuadratic_iff (K : Type u) [Field K] (n : ℕ) (_hn : 2 ≤ n)
    (hchar : ringChar K = 0 ∨ n * (n ^ 2 - 1) / 24 < ringChar K) :
    IsMinQuadraticGradedComm K (cohomologyDeg K (strictUpperTriangular K n)) ↔ n ≤ 3 := by
  classical
  obtain ⟨isoC⟩ := sln_cohomology_iso_permInversionAlgebra K n hchar; rw [← fR isoC]
  set Ap : Submodule K (zI K n) := ⨆ p ∈ {q : ℕ | 1 ≤ q}, permInversionDeg K n p
  have k : Ap = permInversionAugIdeal K n := LA
    (iSup₂_le fun _ (hp : 1 ≤ _) x hx => hx 1 (by simp [aq]; omega)) fun a ha =>
    b5 a ▸ sum_mem fun π _ => if h1 : π = 1
      then by rw [h1, show a 1 = 0 from ha, zero_smul]; exact zero_mem _
      else smul_mem _ _ <| mem_iSup_of_mem _ <| mem_iSup_of_mem (f6 h1).card_pos
        fun _ ne => if_neg fun e => ne (by rw [e])
  refine ⟨fun ⟨ι, _, deg, R, e, j, hR, _⟩ => not_lt.mp fun s => ?_, fun t => ?_⟩
  · let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    exact gp K s e.1 (fun i => (e.2 (deg i) _).mp
      ⟨_, subset_span ⟨[i], by simp, by simp⟩, rfl⟩ 1
      (by have := j i; rw [aq, card_empty]; omega)) hR
  · let _ : (Ideal.span (DefiningRel K n)).IsTwoSided := instIsTwoSidedRelIdeal K n
    let eQ := fh (K := K) (DefiningRel K n); let d := dR K n
    have ha (y) : eQ (mkAlgHom K _ y) = mkₐ K (relIdeal K n) y := RL K _ _ y
    have r (g') : d.1 (eQ (mkAlgHom K _ (zF K genDeg g'))) =
        zB K (genPerm g') := (congrArg d.1 (ha _)).trans (dc (K := K) g')
    refine ⟨yX n, inferInstance, genDeg, DefiningRel K n, ⟨eQ.trans d.1, fun p _ =>
      (Iff.intro (fun ⟨y, hy, h⟩ => ⟨y, hy, h ▸ (ha y).symm⟩) fun ⟨y, hy, h⟩ =>
        ⟨y, hy, eQ.injective (h ▸ ha y)⟩).trans (d.2 p _)⟩, fun g => (dw g).1, ?_,
      Fintype.linearIndependent_iff.mpr fun f hf g => ?_⟩
    · rintro _ ((⟨a, b, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) | ⟨g, h4, _⟩)
      · exact d7 a b
      · exact sub_mem (d7 _ _) (smul_mem _ _ (d7 _ _))
      · exact (h4.not_gt (TR (fM g) (Nat.lt_succ_of_le t))).elim
    · let Bsq := span K {z : zI K n | ∃ x ∈ Ap, ∃ y ∈ Ap, z = x * y}
      have hB : ∑ g', f g' • d.1 (eQ (mkAlgHom K _ (zF K genDeg g'))) ∈ Bsq :=
        (Quotient.mk_eq_zero Bsq).mp
          (by change Bsq.mkQ _ = 0; simp only [map_sum, MS]; exact hf)
      have w : (∑ g', f g' • d.1 (eQ (mkAlgHom K _ (zF K genDeg g')))) (genPerm g) =
          0 := span_induction (hx := hB) (p := fun (z : zI K n) _ =>
            z (genPerm g) = 0)
        (by rintro _ ⟨_, x, _, y, rfl⟩; exact fN (by rwa [k] at x) (by rwa [k] at y) g)
        rfl
        (fun u v _ _ a b => show u _ + v _ = 0 by rw [a, b, A0])
        (fun c u _ a => show c * u _ = 0 by rw [a, M0])
      rw [gN, sum_eq_single g (fun g' _ ne => by
          rw [r]; exact mul_eq_zero_of_right _ (if_neg (gF.ne ne).symm))
          (by simp), r] at w
      change f g * (if genPerm g = genPerm g then (1 : K) else 0) = 0 at w
      rwa [if_pos rfl, M2] at w

open scoped Classical in
/-- Degree-`1` subalgebra has dimension `Nat.fib (n + 1)`. -/
theorem sln_degOne_subalgebra_finrank_fib (K : Type u) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    finrank K
      (adjoin K (permInversionDeg K n 1 : Set (PermInversionAlgebra K n))) =
    Nat.fib (n + 1) :=
  let d (m : ℕ) := {J ∈ (range m).powerset | ∀ i ∈ J, i + 1 ∉ J}
  have jc (m) : #(d m) = Nat.fib (m + 2) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | k
      · rfl
      · rw [show d 1 = {∅, {0}} by
          ext J; simp only [d, mem_filter, mem_powerset, range_one, subset_singleton_iff,
            mem_insert, mem_singleton, and_iff_left_iff_imp]
          rintro (rfl | rfl) <;> simp]; rfl
      · rw [← card_filter_add_card_filter_not (s := d (k + 2)) (k + 1 ∈ ·), Nat.fib_add_two,
          ← ih k (by omega), ← ih (k + 1) (by omega)]; congr 1
        · exact card_nbij' (·.erase (k + 1)) (insert (k + 1))
            (fun J h => by
              change J ∈ (d (k + 2)).filter (k + 1 ∈ ·) at h; change J.erase (k + 1) ∈ d k
              simp only [d, mem_filter, mem_powerset, Finset.subset_iff, mem_range, mem_erase]
                at h ⊢
              exact ⟨fun x ⟨_, m⟩ => by
                have := h.1.1 m; have : x ≠ k := fun e => h.1.2 x m (e ▸ h.2); omega,
                fun _ a b => h.1.2 _ a.2 b.2⟩)
            (fun I h => by
              change I ∈ d k at h; change insert (k + 1) I ∈ (d (k + 2)).filter (k + 1 ∈ ·)
              simp only [d, mem_filter, mem_powerset, Finset.subset_iff, mem_range, mem_insert]
                at h ⊢
              exact ⟨⟨by rintro _ (rfl | x); · omega
                         · have := h.1 x; omega,
                by rintro _ (rfl | x) (y | y)
                   · omega
                   · have := h.1 y; omega
                   · have := h.1 x; omega
                   · exact h.2 _ x y⟩, inl trivial⟩)
            (fun _ h => IE (z1.mp h).2) fun I h => erase_insert fun m => by
              have := mem_range.mp (mem_powerset.mp (z1.mp h).1 m); omega
        · congr 1; ext; simp only [d, mem_filter, mem_powerset, subset_iff, mem_range]
          exact ⟨fun ⟨⟨s, i⟩, r⟩ => ⟨fun x m => lt_of_le_of_ne (Nat.le_of_lt_succ (s m))
              fun e => r (e ▸ m), i⟩,
            fun ⟨s, i⟩ => ⟨⟨fun _ m => Nat.lt_succ_of_lt (s m), i⟩, fun m => (s m).false⟩⟩
  let W : Finset (Perm (Fin n)) := {π | ∀ p ∈ permInvSet π, p.1.1.1 + 1 = p.1.2.1}
  let z (J : Finset ℕ) : Finset (yV n) := {p | p.1.1.1 ∈ J ∧ p.1.1.1 + 1 = p.1.2.1}
  have tB {J} (h : ∀ i ∈ J, i + 1 ∉ J) : zK (z J) :=
    ⟨fun _ _ _ _ _ a b => by simp only [z, mem_filter, MU, true_and, aY] at a b
                             exact (h _ a.1 (a.2 ▸ b.1)).elim,
     fun i j l a b m => by
       have hm : i.1 + 1 = l.1 := (z1.mp m).2.2
       have : i.1 < j.1 := a; have : j.1 < l.1 := b; omega⟩
  have wI {π} (h : π ∈ W) : (permInvSet π).image (·.1.1.1) ∈ d (n - 1) ∧
      permInvSet π = z ((permInvSet π).image (·.1.1.1)) := by
    have w := (z1.mp h).2; refine ⟨z1.mpr ⟨mem_powerset.mpr fun _ m => let ⟨p, g, e⟩ := z3.mp m
        mem_range.mpr (by have := w p g; have := p.1.2.2; omega), fun _ a b => by
        obtain ⟨p, g, rfl⟩ := z3.mp a; obtain ⟨q, hq, e⟩ := z3.mp b
        have := w p g; have := w q hq; have t : p.1.2 = q.1.1 := FX (by omega)
        have je : mkPosPair p.1.2 q.1.2 (t ▸ q.2) ∈ permInvSet π := by
          have : mkPosPair p.1.2 q.1.2 (t ▸ q.2) = q := SX (PX t rfl); rwa [this]
        have h3 := w _ ((a6 π).1 p.1.1 p.1.2 q.1.2 p.2 (t ▸ q.2) g je)
        change p.1.1.1 + 1 = q.1.2.1 at h3; omega⟩,
      ext fun p => ⟨fun m => z1.mpr ⟨MU _, z7 _ m, w p m⟩, fun m => by
        obtain ⟨hi, _⟩ := (z1.mp m).2; obtain ⟨q, hq, e⟩ := z3.mp hi; have := w q hq
        convert hq; exact SX (PX (FX e.symm) (FX (by omega)))⟩⟩
  let subA : Subalgebra K (zI K n) :=
    { carrier := {a | ∀ π ∉ W, a π = 0}
      add_mem' := fun {a b} ha hb π h => show a π + b π = 0 by rw [ha π h, hb π h, A0]
      mul_mem' := fun ha hb _ h => cZ fun _ u x y => h <| z1.mpr ⟨MU _,
        fun p m => (z2.mp (u ▸ m)).elim
          ((z1.mp (of_not_not fun r => x (ha _ r))).2 p)
          ((z1.mp (of_not_not fun r => y (hb _ r))).2 p)⟩
      algebraMap_mem' := fun c π h => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact mul_eq_zero_of_right c (if_neg fun e => h (by simp [W, e, aq])) }
  have jd : adjoin K (permInversionDeg K n 1 : Set _) = subA := LA
    (Algebra.adjoin_le fun a ha π h => ha π fun h1 => h <| z1.mpr ⟨MU _, fun q hq => by
      obtain ⟨_, g⟩ := card_eq_one.mp h1; obtain ⟨_, hr, e⟩ := dr ⟨q, hq⟩
      rw [g] at hq hr; rwa [z6.mp hq, ← z6.mp hr]⟩)
    fun a ha => b5 a ▸ sum_mem fun π _ => if hπ : π ∈ W then Subalgebra.smul_mem _ (by
      induction hk : #(permInvSet π) generalizing π with
      | zero => exact ak n ((card_eq_zero.mp hk).trans (aq n).symm) ▸
                  one_mem _
      | succ k ih =>
        obtain ⟨p, g⟩ := card_pos.mp (by omega : 0 < #(permInvSet π)); obtain ⟨hi, he⟩ := wI hπ
        have ep : p.1.1.1 + 1 = p.1.2.1 := (z1.mp hπ).2 p g; obtain ⟨s, hs⟩ := bq (S := {p}) (by
          rw [show ({p} : Finset _) = z {p.1.1.1} by
            ext q; simp only [mem_singleton, z, mem_filter, MU, true_and]
            exact ⟨by rintro rfl; exact ⟨rfl, ep⟩, fun ⟨a, b⟩ => SX (PX (FX a) (FX (by omega)))⟩]
          exact tB (by simp))
        obtain ⟨τ, hτ⟩ := bq (S := (permInvSet π).erase p) (by
          rw [show (permInvSet π).erase p = z (((permInvSet π).image (·.1.1.1)).erase p.1.1.1) by
            ext q; simp only [mem_erase, z, mem_filter, MU, true_and]
            refine ⟨fun ⟨ne, m⟩ => ⟨⟨fun a => ne (SX (PX (FX a)
                (FX (by have := (z1.mp hπ).2 q m; omega)))),
              z7 _ m⟩, (z1.mp hπ).2 q m⟩,
              fun ⟨⟨ne, m⟩, b⟩ => ⟨fun e => ne (congrArg (·.1.1.1) e), ?_⟩⟩
            rw [he]; exact z1.mpr ⟨MU _, m, b⟩]
          exact tB fun _ x y => (z1.mp hi).2 _ (mem_of_mem_erase x) (mem_of_mem_erase y))
        have eq : permBasis K π = (shuffleSign (permInvSet s) (permInvSet τ) : K) •
            (zB K s * zB K τ) := by
          rw [permBasis_mul_eq s τ π (by simp [hs, hτ]) (by simp [hs, hτ, IE g]),
            SM, ← CM, au, Int.cast_one, one_smul]
        rw [show spBasis K π = permBasis K π from rfl, eq]
        have jf : zB K s ∈ permInversionDeg K n 1 := fun σ ne =>
          if_neg fun e : σ = s => ne (by rw [e, hs, card_singleton])
        have hτW : τ ∈ W := z1.mpr ⟨MU _, fun q m =>
          (z1.mp hπ).2 q (mem_of_mem_erase (by rwa [hτ] at m))⟩
        exact Subalgebra.smul_mem _ (mul_mem (subset_adjoin jf)
          (ih τ (MU τ) hτW (by rw [hτ, CE g, hk]; rfl))) _) _
      else by rw [ha π hπ, zero_smul]; exact zero_mem _
  have jg : finrank K subA = W.card := (LinearEquiv.finrank_eq
    ({ toFun := fun (a : subA) (π : W) => a.1 π.1
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
       invFun := fun f => ⟨fun π => if h : π ∈ W then f ⟨π, h⟩ else 0, fun _ h => dif_neg h⟩
       left_inv := fun a => SX (funext fun π => by by_cases h : π ∈ W <;> simp [h, a.2 π])
       right_inv := fun f => funext fun ⟨_, h⟩ => dif_pos h } : subA ≃ₗ[K] (W → K))).trans
    (by simp)
  (by
  rw [jd, jg, show n + 1 = n - 1 + 2 by omega, ← jc (n - 1)]
  exact card_bij (fun π _ => (permInvSet π).image fun p : yV n => p.1.1.1)
    (fun _ h => (wI h).1 : ∀ π ∈ W, _ ∈ d (n - 1))
    (fun _ a _ b e => ak n ((wI a).2.trans (e ▸ (wI b).2.symm))) fun J h =>
    let ⟨s, i⟩ := z1.mp h; let ⟨π, hπ⟩ := bq (tB i)
    ⟨π, z1.mpr ⟨MU _, fun _ m => (z1.mp (hπ ▸ m)).2.2⟩, ext fun x => by
      simp only [hπ, z, mem_image, mem_filter, MU, true_and]
      exact ⟨fun ⟨_, m, e⟩ => e ▸ m.1, fun m => let _ := mem_range.mp (mem_powerset.mp s m)
        ⟨mkPosPair ⟨x, by omega⟩ ⟨x + 1, by omega⟩ (mk_lt_mk.mpr (by omega)), ⟨m, rfl⟩, rfl⟩⟩⟩)

theorem sln_lowRank_presentations (K : Type u) [Field K] :
    simplePermCount 3 = 0 ∧
    simplePermCount 4 = 2 ∧
    Fintype.card (GenIndex 2) = 1 ∧
    Fintype.card (GenIndex 3) = 4 ∧
    Fintype.card (GenIndex 4) = 12 ∧
    (relR2 K 3).ncard = 1 ∧ (relR3 K 3).ncard = 0 ∧
    (relR2 K 4).ncard = 5 ∧ (relR3 K 4).ncard = 1 ∧ (relR3b K 4).ncard = 1 ∧
    maxGenDegVal 2 = 1 ∧ maxGenDegVal 3 = 2 ∧ maxGenDegVal 4 = 4 ∧ maxGenDegVal 5 = 6 :=
  have a : simplePermCount 4 = 2 := by
    let o := oscSimple (le_refl 4)
    have f {σ : Perm (Fin 4)} (hs : IsSimplePerm σ) (hl : (σ 0).1 < 2) : σ = o := by
      have eq (i k : Fin 4) : k.1 = i.1 ↔ (σ k).1 = (σ i).1 :=
        ⟨fun e => by rw [FX e], fun e => by rw [σ.injective (FX e)]⟩
      have : (σ 0).1 = 1 := of_not_not fun _ => by
        have := hs.2 1 4 (by omega) le_rfl ⟨1, fun k => by have := eq 0 k; omega⟩; omega
      have g (i j : Fin 4) (h : i.1 + 1 = j.1) (c) (hc : c = (σ i).1 ∧ c + 1 = (σ j).1 ∨
          c = (σ j).1 ∧ c + 1 = (σ i).1) : False := by
        have := hs.2 i.1 (i.1 + 2) (by omega) (by omega)
          ⟨c, fun k => by have := eq i k; have := eq j k; omega⟩; omega
      have q : (σ 1).1 = 3 := of_not_not fun _ => by
        have := eq 0 1; have := (σ 1).2; exact g 0 1 rfl (min (σ 0).1 (σ 1).1) (by omega)
      have r : (σ 2).1 = 0 := of_not_not fun _ => by
        have := eq 0 2; have := eq 1 2; have := (σ 2).2; exact g 1 2 rfl 2 (by omega)
      have t : (σ 3).1 = 2 := by
        have := eq 0 3; have := eq 1 3; have := eq 2 3; have := (σ 3).2; omega
      exact EX fun | 0 => FX ‹_› | 1 => FX q | 2 => FX r | 3 => FX t
    have b : (univ.filter fun σ : Perm (Fin 4) => IsSimplePerm σ) = {o, permRev o} :=
      ext fun σ => ⟨fun h => let s := (z1.mp h).2
        if l : (σ 0).1 < 2 then by simp [f s l]
        else by rw [← c6 σ, f (aH s)
                  (by change 3 - (σ 0).1 < 2; have := (σ 0).2; omega)]; simp,
        fun h => z1.mpr ⟨MU _, (z5.mp h).elim
          (fun e => e ▸ c5 (le_refl 4))
          fun e => z6.mp e ▸ aH (c5 (le_refl 4))⟩⟩
    change (univ.filter IsSimplePerm).card = 2; rw [b]; exact card_pair (dP (by omega) o).symm
  have p := sln_definingRel_minimal K 3 (by omega); have d := sln_definingRel_minimal K 4 (by omega)
  ⟨simplePermCount_three, a, by rw [card_genIndex 2]; rfl, by rw [card_genIndex 3]; rfl,
    by rw [card_genIndex 4, Icc_self, sum_singleton, a]; rfl, p.2.1, p.2.2.1, d.2.1,
    by rw [d.2.2.1, Icc_self, sum_singleton, a]; rfl,
    by rw [d.2.2.2.1]; rfl, rfl, rfl, rfl, rfl⟩
end MinimalityAndDichotomy
private lemma gu (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L] :
  DirectSum.IsInternal (cohomologyDeg K L) :=
  have a (p) : Injective (cohomologyOf K L p) := fun u v h =>
    (DirectSum.component.lof_self K p u).symm.trans
      ((congrArg (component K ℕ _ p) h).trans (DirectSum.component.lof_self K p v))
  let g (p) := LinearEquiv.ofInjective (cohomologyOf K L p) (a p)
  (by
  obtain ⟨F, hF, hFe⟩ : ∃ F : (⨁ p, cohomologyDeg K L p) →ₗ[K] yF K L,
      (∀ p u, F (lof K ℕ _ p u) = u.1) ∧ F = toModule K ℕ _ fun p => (cohomologyDeg K L p).subtype
    := ⟨_, fun p _ => toModule_lof K p _, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : yF K L →ₗ[K] ⨁ p, cohomologyDeg K L p,
      ∀ p u, G (lof K ℕ _ p u) = lof K ℕ (fun q => cohomologyDeg K L q) p (g p u) :=
    ⟨toModule K ℕ _ fun p => (lof K ℕ _ p).comp (g p).toLinearMap, fun p _ => toModule_lof K p _⟩
  have l : F.comp G = .id := DirectSum.linearMap_ext K fun p => LX fun u => by
    change F (G (lof K ℕ _ p u)) = _; rw [hG]; exact hF p (g p u)
  have r : G.comp F = .id := DirectSum.linearMap_ext K fun p => LX fun ⟨_, u, b⟩ => by
    subst b; change G (F (lof K ℕ _ p _)) = _; rw [hF]; exact hG p u
  rw [show DirectSum.IsInternal (cohomologyDeg K L) ↔ Bijective F from hFe ▸ Iff.rfl]
  exact ⟨fun _ _ h => (LinearMap.congr_fun r _).symm.trans
    ((congrArg G h).trans (LinearMap.congr_fun r _)), fun x => ⟨G x, LinearMap.congr_fun l x⟩⟩)
private lemma zY {K A : Type*} [Field K] [Ring A] [Algebra K A] {M : ℕ → Type*}
  [∀ p, AddCommMonoid (M p)] [∀ p, Module K (M p)] {Ad : ℕ → Submodule K A}
  (hi : DirectSum.IsInternal Ad) (e : ∀ p, M p ≃ₗ[K] Ad p) :
  Bijective (toModule K ℕ A fun p => (Ad p).subtype.comp (e p).toLinearMap) :=
  let F := toModule K ℕ (⨁ p, M p) fun p => (lof K ℕ M p).comp (e p).symm.toLinearMap
  let G := toModule K ℕ _ fun p => (lof K ℕ (fun q => Ad q) p).comp (e p).toLinearMap
  let H := toModule K ℕ A fun p => (Ad p).subtype.comp (e p).toLinearMap
  have c (z) : H (F z) = toModule K ℕ A (fun p => (Ad p).subtype) z := LinearMap.congr_fun
    (show H.comp F = toModule K ℕ A fun p => (Ad p).subtype from
      DirectSum.linearMap_ext K fun p => LX fun v => by
        change H (F (lof K ℕ _ p v)) =
          toModule K ℕ A (fun q => (Ad q).subtype) (lof K ℕ (fun q => Ad q) p v)
        rw [toModule_lof, LC, toModule_lof, toModule_lof]
        exact congrArg Subtype.val ((e p).apply_symm_apply v)) z
  have l (x) : F (G x) = x := LinearMap.congr_fun (show F.comp G = .id from
    DirectSum.linearMap_ext K fun p => LX fun u => by
      change F (G (lof K ℕ M p u)) = lof K ℕ M p u; rw [toModule_lof, LC, toModule_lof]
      exact congrArg (lof K ℕ M p) ((e p).symm_apply_apply u)) x
  ⟨fun x y h => by rw [← l x, ← l y] at h ⊢; exact congrArg F (hi.1 ((c _).symm.trans
    (h.trans (c _)))), fun a => let ⟨z, hz⟩ := hi.2 a; ⟨F z, (c z).trans hz⟩⟩
private lemma zZ {K A : Type*} [Field K] [Ring A] [Algebra K A] {L : Type*} [LieRing L]
  [LieAlgebra K L] [FiniteDimensional K L] (f : ∀ p, zN K L p →ₗ[K] A)
  (h : ∀ p q (u : Cocycle K L p) (v : Cocycle K L q), f (p + q) (yN ⟨_, bR u v⟩) =
    f p (yN u) * f q (yN v)) (x y : yF K L) :
  toModule K ℕ A f (x * y) = toModule K ℕ A f x * toModule K ℕ A f y := by
  obtain ⟨φ, hφ⟩ : ∃ φ : yF K L →ₗ[K] A,
      (∀ p u, φ (DirectSum.of _ p u) = f p u) ∧ φ = toModule K ℕ A f :=
    ⟨toModule K ℕ A f, fun p u => toModule_lof K p u, rfl⟩
  rw [← hφ.2]; refine DirectSum.induction_on x (by rw [zero_mul, MZ, zero_mul]) (fun p u =>
    DirectSum.induction_on y (by rw [mul_zero, MZ, mul_zero]) (fun q v => by
      obtain ⟨u, rfl⟩ := cN u; obtain ⟨v, rfl⟩ := cN v
      rw [of_mul_of, show GradedMonoid.GMul.mul _ _ = _ from bD p q u v, hφ.1, hφ.1, hφ.1]
      exact h p q u v)
      fun a b r s => by rw [mul_add, MD, r, s, MD, mul_add])
    fun a b r s => by rw [add_mul, MD, r, s, MD, add_mul]
private lemma zU {K A : Type*} [Field K] [Ring A] [Algebra K A] {L : Type*} [LieRing L]
  [LieAlgebra K L] [FiniteDimensional K L] {Ad : ℕ → Submodule K A}
  (hi : DirectSum.IsInternal Ad) (e : ∀ p, zN K L p ≃ₗ[K] Ad p)
  (h1 : (e 0 (cohomologyOne K L) : A) = 1)
  (hm : ∀ p q (u : Cocycle K L p) (v : Cocycle K L q), (e (p + q) (yN ⟨_, bR u v⟩) : A) =
      (e p (yN u) : A) * (e q (yN v) : A)) :
  Nonempty (GradedAlgEquiv K (cohomologyDeg K L) Ad) := by
  let φp (p) := (Ad p).subtype.comp (e p).toLinearMap
  obtain ⟨ev, hev⟩ : ∃ ev : yF K L ≃ₐ[K] A, ∀ p u, ev (lof K ℕ _ p u) = e p u :=
    ⟨.ofLinearEquiv (.ofBijective (toModule K ℕ A φp) (zY hi e))
      ((toModule_lof K 0 _).trans h1) (zZ φp hm), fun p u => toModule_lof K p u⟩
  exact ⟨⟨ev, fun p a => ⟨by rintro ⟨u, rfl⟩; change ev (lof K ℕ _ p u) ∈ Ad p; rw [hev]
                             exact (e p u).2,
    fun ha => ⟨(e p).symm ⟨ev a, ha⟩, ev.injective
      ((hev p _).trans (congrArg Subtype.val ((e p).apply_symm_apply _)))⟩⟩⟩⟩
end Mathoverflow390465

open OMA.S_mo_390465 in
theorem OMA.solution : type_of% @OMA.S_mo_390465.main := by
 exact open Mathoverflow390465 (ceRaw cohomologyMk cohomologyOf cohomologyDeg pQ CohomologyAlgebra
  cohomologyCup cochainWedge strictUpperTriangular blockGen blockChainStep blockChainProd genRev
  r3Sign relIdeal PresentedAlgebra sln_definingRel_minimal mathoverflow_390465_charZero
  sln_isQuadratic_iff IsMinQuadraticGradedComm fgcLift RL bR bD cP dV en fR gu zU) in open Submodule
  (subset_span liftQ span_le span_induction add_mem smul_mem) in open Submodule.Quotient (mk
  mk_surjective mk_eq_zero) in open DirectSum (of component of_mul_of) in open RingQuot (mkAlgHom
  mkAlgHom_rel liftAlgHom ringQuot_ext') in open FreeAlgebra (lift lift_ι_apply hom_ext) in open
  Finset (sum_congr mem_image mem_filter mem_univ mem_union mem_coe mem_image_of_mem filter_congr
  card_image_le card) in open Ideal.Quotient (mkₐ liftₐ eq_zero_iff_mem algHom_ext) in open List
  (map_map map_congr_left ofFn_eq_map map_ofFn) in open LinearEquiv (ofBijective ofInjective
  ofInjective_apply) in open AlgEquiv (ofAlgHom) in open Function (Injective) in fun K _ _ n hn =>
  by
  let L := StrictUpperTriangular K n
  let MGD := Mathoverflow390465.genDeg (n := n); let MLC := Mathoverflow390465.LieCohomology K
  have hdf (p) (f : Cochain K L p) (x) :
      ceDiff K p f x = Mathoverflow390465.differential K L p f x := by
    cases p with | zero => rfl | succ q =>
      change _ = ceRaw K f x; simp only [ceDiff, ceRaw]
      exact sum_congr rfl fun r _ => sum_congr (Finset.ext fun _ => mem_filter.trans
        ((and_iff_right (mem_univ _)).trans Finset.mem_Ici.symm)) fun s _ => by
        congr 2
  have hZ (p) : Cocycle K L p = Mathoverflow390465.Cocycle K L p := match p with
    | 0 => SetLike.ext fun _ => ⟨fun _ => AlternatingMap.ext fun _ => rfl, fun _ => trivial⟩
    | q + 1 => SetLike.ext fun f => ⟨fun h => AlternatingMap.ext fun x =>
        (hdf (q + 1) f x).symm.trans (h x),
        fun h x => (hdf (q + 1) f x).trans (DFunLike.congr_fun h x)⟩
  have hB (p) : Coboundary K L p = Mathoverflow390465.Coboundary K L p := by
    cases p with | zero => rfl | succ q =>
      refine le_antisymm (span_le.mpr fun f ⟨g, h⟩ =>
        ⟨g, AlternatingMap.ext fun x => (hdf q g x).symm.trans (h x).symm⟩) ?_
      rintro _ ⟨g, rfl⟩; exact subset_span ⟨g, fun x => (hdf q g x).symm⟩
  let hHh (p) : LieCohomology K L p →ₗ[K] MLC L p :=
    liftQ _ ⟨⟨fun f => cohomologyMk ⟨f.1, hZ p ▸ f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      fun _ hf => Subtype.ext ((mk_eq_zero _).mpr (hB p ▸ hf))
  obtain ⟨hHe, hHa⟩ : ∃ e : ∀ p, LieCohomology K L p ≃ₗ[K] MLC L p,
      ∀ p u, e p (mk u) = cohomologyMk ⟨u.1, hZ p ▸ u.2⟩ :=
    ⟨fun p => ofBijective (hHh p) ⟨fun a b h => by
      obtain ⟨f, rfl⟩ := mk_surjective _ a; obtain ⟨g, rfl⟩ := mk_surjective _ b
      exact (Submodule.Quotient.eq _).mpr (show f.1 - g.1 ∈ Coboundary K L p from
        (hB p).symm ▸ (Submodule.Quotient.eq _).mp (congrArg Subtype.val h)),
      by rintro ⟨_, f, hf, rfl⟩; exact ⟨mk ⟨f, (hZ p).symm ▸ hf⟩, rfl⟩⟩, fun _ _ => rfl⟩
  let CA := CohomologyAlgebra K L; let Cd := cohomologyDeg K L
  have hij (p) : Injective (cohomologyOf K L p) := fun u v h =>
    (component.lof_self K p u).symm.trans
      ((congrArg (component K ℕ _ p) h).trans (component.lof_self K p v))
  let eC (p) : LieCohomology K L p ≃ₗ[K] Cd p := (hHe p).trans (ofInjective _ (hij p))
  have heC (p) (u : Cocycle K L p) : (eC p (mk u) : CA) =
      of (MLC L) p (cohomologyMk ⟨u.1, hZ p ▸ u.2⟩) := by
    change (ofInjective _ (hij p) (hHe p (mk u)) : CA) = _
    rw [ofInjective_apply, hHa]; rfl
  have hwg {p q} (f : Cochain K L p) (g : Cochain K L q) (x) :
      cochainWedge p q f g x = wedgeVal f g x := sum_congr
    (by ext; simp only [mem_filter]; rfl) fun _ _ => (mul_assoc ..).symm
  have hCA : IsCohomologyAlgebra K L Cd := ⟨gu K L, eC, by rw [heC]; rfl, fun p q f g w hw => by
    change (eC p (mk f) : CA) * (eC q (mk g) : CA) = (eC (p + q) (mk w) : CA)
    rw [heC, heC, heC, of_mul_of]
    exact congrArg (of (MLC L) (p + q))
      ((bD p q ⟨f.1, hZ p ▸ f.2⟩ ⟨g.1, hZ q ▸ g.2⟩).trans (congrArg cohomologyMk
        (Subtype.ext (AlternatingMap.ext fun x => (hwg f.1 g.1 x).trans (hw x).symm))))⟩
  have hCu (A) [Ring A] [Algebra K A] (Ad : ℕ → Submodule K A) :
      IsCohomologyAlgebra K L Ad → Nonempty (Mathoverflow390465.GradedAlgEquiv K Cd Ad) :=
    fun ⟨hi, e, he1, hem⟩ =>
    let ep (p) := (hHe p).symm.trans (e p)
    have hP (r) (w : Cocycle K L r) : (ep r (cohomologyMk ⟨w.1, hZ r ▸ w.2⟩) : A) = e r (mk w) :=
      congrArg (fun z => (e r z : A)) ((hHe r).symm_apply_eq.mpr (hHa r w).symm)
    zU hi ep ((hP 0 (unitCocycle K L)).trans he1) fun p q u v =>
      (hP _ ⟨_, (hZ _).symm ▸ bR u v⟩).trans ((hem p q ⟨u.1, (hZ p).symm ▸ u.2⟩
        ⟨v.1, (hZ q).symm ▸ v.2⟩ _ (hwg u.1 v.1)).symm.trans (congrArg₂ (· * ·)
          (hP p ⟨u.1, (hZ p).symm ▸ u.2⟩).symm (hP q ⟨v.1, (hZ q).symm ▸ v.2⟩).symm))
  let gTo : GenIndex n ≃ Mathoverflow390465.GenIndex n :=
    ⟨fun g => ⟨g.1, g.2, g.3, g.4, g.5, g.6⟩, fun g => ⟨g.1, g.2, g.3, g.4, g.5, g.6⟩,
      fun g => by cases g; rfl, fun g => by cases g; rfl⟩
  let MGI := Mathoverflow390465.genInvSet (n := n)
  have gi (g) : genInvSet g = MGI (gTo g) := Finset.ext fun x =>
    ⟨fun h => mem_filter.mpr ⟨@mem_univ _ (Subtype.fintype _) x, (mem_filter.mp h).2⟩,
     fun h => mem_filter.mpr ⟨@mem_univ _ (Subtype.fintype _) x, (mem_filter.mp h).2⟩⟩
  have hdg (g) : genDeg g = MGD (gTo g) := congrArg card (gi g)
  have hlt (g h) : genLt g h ↔ gTo g < gTo h := Iff.rfl
  let FG := fgcGen K (ι := GenIndex n) genDeg
  let MG := Mathoverflow390465.fgcGen K (ι := Mathoverflow390465.GenIndex n)
    MGD
  obtain ⟨fTo, hfG⟩ : ∃ e : FreeGradedCommAlgebra K (GenIndex n) genDeg ≃ₐ[K]
      Mathoverflow390465.FreeGradedCommAlgebra K _ MGD,
      ∀ g, e (fgcGen K genDeg g) = MG (gTo g) :=
    ⟨ofAlgHom (liftAlgHom K ⟨lift K fun g => MG (gTo g), fun {_ _} hr => by
      rcases hr with ⟨i, j, rfl, rfl⟩ | ⟨i, ho, rfl, rfl⟩
      · rw [map_mul, map_smul, map_mul, lift_ι_apply, lift_ι_apply, hdg, hdg]; exact dV _ _ _
      · rw [map_mul, map_zero, lift_ι_apply]; exact en _ _ (hdg i ▸ ho)⟩)
      (fgcLift MGD (fun g => FG (gTo.symm g))
        (fun i j => by dsimp only [FG, fgcGen]; rw [← map_mul, ← map_mul, ← map_smul]
                       exact mkAlgHom_rel K (Or.inl ⟨_, _, rfl,
                         by rw [hdg, hdg, gTo.apply_symm_apply, gTo.apply_symm_apply]⟩))
        fun i ho => by dsimp only [FG, fgcGen]
                       rw [← map_mul, ← map_zero (mkAlgHom K (gcommRel K genDeg))]
                       exact mkAlgHom_rel K
                         (Or.inr ⟨_, by rwa [hdg, gTo.apply_symm_apply], rfl, rfl⟩))
      (ringQuot_ext' K _ _ (hom_ext (funext fun g =>
        (congrArg _ ((RL K _ _ _).trans (lift_ι_apply _ g))).trans
          ((RL K _ _ _).trans ((lift_ι_apply _ _).trans (congrArg MG (gTo.apply_symm_apply g)))))))
      (ringQuot_ext' K _ _ (hom_ext (funext fun g =>
        (congrArg _ ((RL K _ _ _).trans (lift_ι_apply _ g))).trans
          ((RL K _ _ _).trans ((lift_ι_apply _ _).trans (congrArg FG (gTo.symm_apply_apply g))))))),
      fun g => (RL K _ _ _).trans (lift_ι_apply _ g)⟩
  have hbk (g : GenIndex n) (c₀ c₁ c₂) (u : c₀ < c₁) (v : c₁ < c₂) :
      IsBlockGen g c₀ c₁ c₂ ↔ gTo g = blockGen c₀ c₁ c₂ u v :=
    ⟨fun ⟨ha, h0, h1, h2⟩ => by
        rcases g with ⟨ar, ct, sm, q, qs, qn⟩; dsimp only at ha h0 h1 h2; subst ha
        refine cP rfl (fun | 0 => h0 | 1 => h1 (by omega) | 2 => h2) fun i => ?_
        have ne : (q 1).1 ≠ (q 0).1 := fun e => Fin.zero_ne_one (q.injective (Fin.ext e)).symm
        have q0 : (q 0).1 = 1 := by
          have := (q 0).2; have := (q 1).2; by_contra; exact qn (Equiv.ext fun
            | 0 => Fin.ext (by dsimp; omega) | 1 => Fin.ext (by dsimp; omega))
        have := (q 1).2; exact match i with | 0 => q0 | 1 => show (q 1).1 = 0 by omega,
      fun he => by
        have ha : g.arity = 2 := congrArg Mathoverflow390465.GenIndex.arity he
        rcases g with ⟨ar, ct, _, _, _, _⟩; dsimp only [gTo] at he ha; subst ha
        have hc : ct = (blockGen c₀ c₁ c₂ u v).cut := by cases he; rfl
        exact ⟨rfl, congrFun hc 0, fun _ => congrFun hc 1, congrFun hc 2⟩⟩
  have hr0 (g g' : GenIndex n) (hr : 4 ≤ g.arity) :
      IsRevPartner g g' ↔ gTo g' = genRev (gTo g) :=
    ⟨fun ⟨ha, hc, hq⟩ => cP ha.symm
      (fun i => (hc (i.cast (congrArg (· + 1) ha.symm))).symm.trans (by congr 1))
      fun i => by dsimp [genRev, gTo]; rw [if_pos hr]
                  change (g'.4 i).1 = g.1 - 1 - (g.4 (i.cast ha.symm)).1
                  have := hq (i.cast ha.symm); dsimp at this; omega,
      fun he => by
        have ha : g.arity = g'.arity := (congrArg Mathoverflow390465.GenIndex.arity he).symm
        rcases g with ⟨a1, c1, s1, q1, p1, n1⟩; rcases g' with ⟨a2, c2, _, q2, _, _⟩
        dsimp only [gTo] at ha he hr ⊢; subst ha
        have hc : c2 = (genRev ⟨a1, c1, s1, q1, p1, n1⟩).cut := by cases he; rfl
        have hq : q2 = (genRev ⟨a1, c1, s1, q1, p1, n1⟩).quot := by cases he; rfl
        refine ⟨rfl, fun i => (congrFun hc i).symm, fun i => ?_⟩
        have qe : (q2 i).1 = a1 - 1 - (q1 i).1 := by
          have := congrArg (fun f => (f i).1) hq; dsimp only [genRev] at this
          rw [if_pos hr] at this; exact this
        change (q2 i).1 + (q1 i).1 + 1 = a1; have := (q1 i).2; omega⟩
  let _ : DecidableEq (PosPair n) := inferInstanceAs (DecidableEq {p : Fin n × Fin n // p.1 < p.2})
  have gc (a b) : Disjoint (genInvSet a) (genInvSet b) ∧ IsBiconvex (genInvSet a ∪ genInvSet b) ↔
      Disjoint (MGI (gTo a)) (MGI (gTo b)) ∧
        Mathoverflow390465.IsPairBiconvex (MGI (gTo a) ∪ MGI (gTo b)) := by
    have m {x} : x ∈ genInvSet a ∪ genInvSet b ↔ x ∈ MGI (gTo a) ∪ MGI (gTo b) :=
      mem_union.trans ((or_congr (by rw [gi]) (by rw [gi])).trans mem_union.symm)
    exact and_congr (by rw [gi, gi]; rfl) ⟨fun ⟨p, q⟩ => ⟨fun i j k l r u v => m.mp (p i j k l r
      (m.mpr u) (m.mpr v)), fun i j k l r u => (q i j k l r (m.mpr u)).imp m.mp m.mp⟩, fun ⟨p, q⟩ =>
      ⟨fun i j k l r u v => m.mpr (p i j k l r (m.mp u) (m.mp v)), fun i j k l r u =>
        (q i j k l r (m.mp u)).imp m.mpr m.mpr⟩⟩
  have ps (A B : Finset (Mathoverflow390465.PosPair n)) :
      pairShuffleSign A B = Mathoverflow390465.shuffleSign A B :=
    congrArg ((-1 : ℤ) ^ card ·) (filter_congr fun _ _ => Iff.rfl)
  let RI := relIdeal K n; let gs := gTo.apply_symm_apply
  let fs := fTo.apply_symm_apply; let ft := fTo.symm_apply_apply
  let DR := DefiningRel K n; let MDR := Mathoverflow390465.DefiningRel K n
  have hRl : fTo '' DR = MDR := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, (⟨g₁, g₂, ho, nb, rfl⟩ | ⟨c₀, c₁, c₂, c₃, g1, g2, g3, g4, u, v, w, b1, b2, b3,
        b4,
        rfl⟩) | ⟨g, g', ch, hr, rv, gl, hc, rfl⟩, rfl⟩
      · exact .inl (.inl ⟨gTo g₁, gTo g₂, ho.imp (hlt _ _).mp fun ⟨e, s⟩ => ⟨e ▸ rfl, s⟩,
          mt (gc g₁ g₂).mpr nb, by rw [map_mul, hfG, hfG]⟩)
      · exact .inl (.inr ⟨c₀, c₁, c₂, c₃, u, v, w, by
          rw [map_sub, map_smul, map_mul, map_mul, hfG, hfG, hfG, hfG, (hbk g1 _ _ _ u v).mp b1,
            (hbk g2 _ _ _ (u.trans v) w).mp b2, (hbk g3 _ _ _ u (v.trans w)).mp b3,
            (hbk g4 _ _ _ v w).mp b4]⟩)
      · have er := (hr0 g g' hr).mp rv; refine .inr ⟨gTo g, hr, er ▸ (hlt g g').mp gl, ?_⟩
        rw [gi, gi, er, ps, map_sub, map_smul, map_mul, hfG, hfG, er]
        refine congrArg (fun z => MG (gTo g) * MG (genRev (gTo g)) - (r3Sign (gTo g) : K) • z) ?_
        rw [map_list_prod, blockChainProd, ← ofFn_eq_map]; congr 1; rw [map_ofFn]; congr 1; funext t
        exact (hfG _).trans (congrArg MG ((hbk _ _ _ _ ((gTo g).3 (Fin.mk_lt_mk.mpr
          t.1.lt_succ_self)) ((gTo g).3 (Fin.mk_lt_mk.mpr (Nat.add_lt_of_lt_sub t.2)))).mp
            (hc t _ _)))
    · rintro _ ((⟨g₁, g₂, ho, nb, rfl⟩ | ⟨c₀, c₁, c₂, c₃, u, v, w, rfl⟩) | ⟨g, hr, gl, rfl⟩)
      · exact ⟨FG (gTo.symm g₁) * FG (gTo.symm g₂), .inl (.inl ⟨_, _, ho.imp (hlt _ _).mpr
          fun ⟨e, s⟩ => ⟨gTo.symm.congr_arg e, s⟩, fun h => nb (by
            have := (gc _ _).mp h; rwa [gs, gs] at this), rfl⟩),
          by rw [map_mul, hfG, hfG, gs, gs]⟩
      · have sb {a b c} (p : a < b) (q : b < c) := (hbk _ a b c p q).mpr (gs _)
        exact ⟨_, .inl (.inr ⟨c₀, c₁, c₂, c₃, _, _, _, _, u, v, w, sb u v, sb (u.trans v) w,
          sb u (v.trans w), sb v w, rfl⟩),
          by rw [map_sub, map_smul, map_mul, map_mul, hfG, hfG, hfG, hfG, gs, gs, gs, gs]⟩
      · have sb {a b c} (p : a < b) (q : b < c) := (hbk _ a b c p q).mpr (gs _)
        refine ⟨_, .inr ⟨gTo.symm g, gTo.symm (genRev g), fun t => gTo.symm (blockChainStep g t),
          hr, (hr0 _ _ hr).mpr (gs _), (hlt _ _).mpr (by rwa [gs, gs]), fun t _ _ => sb (g.3
            (Fin.mk_lt_mk.mpr t.1.lt_succ_self)) (g.3 (Fin.mk_lt_mk.mpr (Nat.add_lt_of_lt_sub
              t.2))), rfl⟩, ?_⟩
        rw [gi, gi, ps, gs, gs, map_sub, map_smul, map_mul, hfG, hfG, gs, gs, map_list_prod,
          map_ofFn]
        refine congrArg (fun z => MG g * MG (genRev g) - (r3Sign g : K) • z) ?_
        rw [blockChainProd, ← ofFn_eq_map]; congr 2; funext t
        exact (hfG _).trans (congrArg MG (gs _))
  let dr (a b : FreeGradedCommAlgebra K (GenIndex n) genDeg) : Prop := a ∈ DR ∧ b = 0
  obtain ⟨qE, hqE, hkr⟩ : ∃ e : RelQuot K DR ≃ₐ[K] PresentedAlgebra K n,
      (∀ z, e (mkAlgHom K dr z) = mkₐ K RI (fTo z)) ∧ ∀ x, x ∈ twoSidedIdeal K DR ↔ fTo x ∈ RI := by
    let ψ : RelQuot K DR →ₐ[K] PresentedAlgebra K n := liftAlgHom K ⟨(pQ K n).comp fTo.toAlgHom,
      by rintro _ _ ⟨h, rfl⟩; rw [map_zero]; exact (eq_zero_iff_mem (I := RI)).mpr
           (Ideal.subset_span (hRl.subset ⟨_, h, rfl⟩))⟩
    let φ0 := (mkAlgHom K dr).comp fTo.symm.toAlgHom
    have hφ : ∀ y ∈ RI, φ0 y = 0 := (Ideal.span_le (I := RingHom.ker φ0.toRingHom)).mpr fun _ z =>
      let ⟨a, ha, e⟩ := hRl.symm.subset z; e ▸ (congrArg (mkAlgHom K dr) (ft a)).trans
        ((mkAlgHom_rel (s := dr) K ⟨ha, rfl⟩).trans (map_zero _))
    exact ⟨ofAlgHom ψ (liftₐ RI φ0 hφ)
      (algHom_ext _ (AlgHom.ext fun x => (RL K _ _ _).trans (congrArg (mkₐ K RI) (fs x))))
      (ringQuot_ext' K _ _ (AlgHom.ext fun x => (congrArg (liftₐ RI φ0 hφ)
        (RL K _ _ x)).trans (congrArg (mkAlgHom K dr) (ft x)))), RL K _ _,
      fun x => ⟨fun hx => (eq_zero_iff_mem (I := RI)).mp ((RL K _ _ x).symm.trans
        ((congrArg ψ hx).trans (map_zero ψ))),
        fun hx => (congrArg (mkAlgHom K dr) (ft x).symm).trans (hφ _ hx)⟩⟩
  obtain ⟨⟨e1⟩, hq0⟩ : Nonempty (Mathoverflow390465.GradedAlgEquiv K
      (Mathoverflow390465.presentedDeg K n) Cd) ∧ (IsMinQuadraticGradedComm K Cd ↔ n ≤ 3) :=
    (fun (S : @LieSubalgebra K (Matrix (Fin n) (Fin n) K) _ LieRing.ofAssociativeRing
        LieAlgebra.ofAssociativeAlgebra) (h : strictUpperTriangular K n = S) => by
      subst h; exact ⟨mathoverflow_390465_charZero K n hn, sln_isQuadratic_iff K n hn
        (.inl (CharP.eq K (ringChar.charP K) (CharP.ofCharZero K)))⟩ :
      ∀ S, strictUpperTriangular K n = S →
        (fun D => Nonempty (Mathoverflow390465.GradedAlgEquiv K
          (Mathoverflow390465.presentedDeg K n) D) ∧ (IsMinQuadraticGradedComm K D ↔ n ≤ 3))
          (@Mathoverflow390465.cohomologyDeg K _ S
            (@LieSubalgebra.lieRing K _ _ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
              S) (@LieSubalgebra.lieAlgebra K _ _ LieRing.ofAssociativeRing
              LieAlgebra.ofAssociativeAlgebra S))) L
      (@LieSubalgebra.ext K _ _ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra _ _
        fun _ => Iff.rfl)
  refine ⟨⟨CA, inferInstance, inferInstance, Cd, hCA⟩, ?_, fun A _ _ Ad hA =>
    let ⟨e2⟩ := hCu A Ad hA; ⟨?_, ?_⟩⟩
  · classical
    have hm0 := sln_definingRel_minimal K n hn
    have hf0 : DR.Finite := (hm0.1.image fTo.symm).subset fun x hx =>
      ⟨fTo x, hRl.subset ⟨x, hx, rfl⟩, ft x⟩
    refine ⟨hf0.toFinset, hf0.coe_toFinset, fun R hRs hRg => ?_⟩
    let R' := R.image fTo
    have h1 : MDR.ncard ≤ R'.card := hm0.2.2.2.2.2.2.2 R'
      (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact (hkr x).mp (hRs hx))
      fun y hy => by
        have hx : fTo.symm y ∈ twoSidedIdeal K (R : Set _) :=
          hRg.symm ▸ (hkr (fTo.symm y)).mpr ((fs y).symm ▸ hy)
        let g0 := (mkAlgHom K fun a b => a ∈ (R' : Set _) ∧ b = 0).comp fTo.toAlgHom
        let θ := liftAlgHom K ⟨g0, fun {a b} (h : a ∈ (R : Set _) ∧ b = 0) => by
          rw [h.2, map_zero]; exact (mkAlgHom_rel K
            ⟨mem_coe.mpr (mem_image_of_mem fTo h.1), rfl⟩).trans (map_zero _)⟩
        change mkAlgHom K _ y = 0; rw [← fs y]
        exact (RL K g0 _ (fTo.symm y)).symm.trans
          ((congrArg θ hx).trans (map_zero θ))
    have hc : hf0.toFinset.card = MDR.ncard := by
      rw [← Set.ncard_coe_finset, hf0.coe_toFinset, ← hRl, Set.ncard_image_of_injective _
        fTo.injective]
    exact hc ▸ h1.trans card_image_le
  · have hsg (g) : fTo.symm (MG g) = FG (gTo.symm g) :=
      fTo.injective ((fs _).trans ((congrArg MG (gs g)).symm.trans (hfG _).symm))
    have hqp (p x) : x ∈ presentedDeg K n p ↔ qE x ∈ Mathoverflow390465.presentedDeg K n p :=
      ⟨fun ⟨z, hz, e⟩ => ⟨fTo z, span_induction (by
          rintro _ ⟨l, rfl, rfl⟩; refine subset_span ⟨l.map gTo, ?_, ?_⟩
          · rw [map_map]; exact congrArg List.sum (map_congr_left fun g _ => (hdg g).symm)
          · rw [map_list_prod, map_map, map_map]
            exact congrArg List.prod (map_congr_left fun g _ => hfG g))
        (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b)
        (fun c _ _ a => by rw [map_smul]; exact smul_mem _ c a) hz, e ▸ (hqE z).symm⟩,
       fun ⟨y, hy, e⟩ => ⟨fTo.symm y, span_induction (by
          rintro _ ⟨l, rfl, rfl⟩; refine subset_span ⟨l.map gTo.symm, ?_, ?_⟩
          · rw [map_map]; exact congrArg List.sum (map_congr_left fun g _ =>
              (hdg (gTo.symm g)).trans (congrArg MGD (gs g)))
          · rw [map_list_prod, map_map, map_map]
            exact congrArg List.prod (map_congr_left fun g _ => hsg g))
        (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b)
        (fun c _ _ a => by rw [map_smul]; exact smul_mem _ c a) hy,
        qE.injective (e.symm ▸ (hqE _).trans (congrArg (mkₐ K RI) (fs y)))⟩⟩
    exact ⟨⟨(qE.trans e1.1).trans e2.1, fun p x =>
      (hqp p x).trans ((e1.2 p (qE x)).trans (e2.2 p (e1.1 (qE x))))⟩⟩
  · rw [← hq0, fR e2]
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      ⟨fun ⟨⟨ea, em⟩, h⟩ => ⟨⟨ea, em⟩, h⟩, fun ⟨⟨ea, em⟩, h⟩ => ⟨⟨ea, em⟩, h⟩⟩
