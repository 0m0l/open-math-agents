import FormalConjectures.GreensOpenProblems.«26»

/-! A uniform positive-density reduction for Green's Open Problem 26. -/

open Set
open scoped BigOperators Pointwise

namespace OMA.R_Green26_green_26_variants_open_R2

private theorem cube_zero {p n : ℕ} [Fact p.Prime]
    {C : Set (𝔽 p n)} (hC : Green26.IsCube C) : 0 ∈ C := by
  obtain ⟨φ, hφ⟩ := hC
  rw [hφ]
  exact ⟨0, fun i => Or.inl rfl, map_zero φ⟩

private theorem cube_boundary {p n : ℕ} [Fact p.Prime]
    {C : Set (𝔽 p n)} (hC : Green26.IsCube C) (S T : Set (𝔽 p n))
    (hST : ∀ b ∈ T, b ∉ S) :
    S.ncard * T.ncard ≤ Nat.card (𝔽 p n) * (p * ((S + C) \ S).ncard) := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, hφ⟩ := hC
  let q (z : 𝔽 p n) (j : ℕ) : 𝔽 p n :=
    fun i => (↑(min j ((φ.symm z) i).val) : ZMod p)
  let w (z : 𝔽 p n) (j : ℕ) : 𝔽 p n := φ (q z j)
  have w_zero (z : 𝔽 p n) : w z 0 = 0 := by
    have h : q z 0 = 0 := by
      funext i
      change (↑(min 0 ((φ.symm z) i).val) : ZMod p) = 0
      simp
    change φ (q z 0) = 0
    rw [h, map_zero]
  have w_end (z : 𝔽 p n) : w z p = z := by
    have h : q z p = φ.symm z := by
      funext i
      change (↑(min p ((φ.symm z) i).val) : ZMod p) = (φ.symm z) i
      rw [min_eq_right (ZMod.val_lt ((φ.symm z) i)).le, ZMod.natCast_zmod_val]
    change φ (q z p) = z
    rw [h, φ.apply_symm_apply]
  have w_step (z : 𝔽 p n) (j : ℕ) : w z (j + 1) - w z j ∈ C := by
    rw [hφ]
    refine ⟨q z (j + 1) - q z j, ?_, map_sub φ _ _⟩
    intro i
    let e := ((φ.symm z) i).val
    change ((↑(min (j + 1) e) : ZMod p) - ↑(min j e) = 0) ∨
      ((↑(min (j + 1) e) : ZMod p) - ↑(min j e) = 1)
    by_cases he : e ≤ j
    · left
      rw [min_eq_right (show e ≤ j + 1 by omega), min_eq_right he, sub_self]
    · right
      rw [min_eq_left (show j + 1 ≤ e by omega), min_eq_left (show j ≤ e by omega)]
      simp only [Nat.cast_add, Nat.cast_one] <;> abel
  let shift (u : S × T) : 𝔽 p n := (u.2 : 𝔽 p n) - (u.1 : 𝔽 p n)
  have hexit (u : S × T) : ∃ j : Fin p,
      (u.1 : 𝔽 p n) + w (shift u) j.val ∈ S ∧
      (u.1 : 𝔽 p n) + w (shift u) (j.val + 1) ∉ S := by
    let f (j : ℕ) : 𝔽 p n := (u.1 : 𝔽 p n) + w (shift u) j
    have h0 : f 0 ∈ S := by
      simpa only [f, w_zero, add_zero] using u.1.property
    have hfp : f p = (u.2 : 𝔽 p n) := by
      change (u.1 : 𝔽 p n) + w (shift u) p = (u.2 : 𝔽 p n)
      rw [w_end]
      dsimp only [shift]
      abel
    have hp : f p ∉ S := by
      rw [hfp]
      exact hST _ u.2.property
    by_contra hn
    have hall (j : ℕ) : j ≤ p → f j ∈ S := by
      induction j with
      | zero => exact fun _ => h0
      | succ j ih =>
          intro hj
          by_contra hj'
          exact hn ⟨⟨j, by omega⟩, ih (by omega), hj'⟩
    exact hp (hall p le_rfl)
  choose j hfrom hto using hexit
  let D : Set (𝔽 p n) := (S + C) \ S
  let v (u : S × T) : 𝔽 p n := (u.1 : 𝔽 p n) + w (shift u) ((j u).val + 1)
  have hv (u : S × T) : v u ∈ D := by
    refine ⟨?_, hto u⟩
    refine Set.mem_add.mpr ⟨_, hfrom u, _, w_step (shift u) (j u).val, ?_⟩
    dsimp only [v]
    abel
  let F : S × T → (𝔽 p n) × (Fin p × D) :=
    fun u => (shift u, j u, ⟨v u, hv u⟩)
  have hF : Function.Injective F := by
    intro u u' h
    have hs : shift u = shift u' := congrArg Prod.fst h
    have hj : j u = j u' :=
      congrArg (fun a : (𝔽 p n) × (Fin p × D) => a.2.1) h
    have hvv : v u = v u' :=
      congrArg (fun a : (𝔽 p n) × (Fin p × D) => a.2.2.val) h
    have ha : (u.1 : 𝔽 p n) = (u'.1 : 𝔽 p n) := by
      change (u.1 : 𝔽 p n) + w (shift u) ((j u).val + 1) =
        (u'.1 : 𝔽 p n) + w (shift u') ((j u').val + 1) at hvv
      rw [hs, hj] at hvv
      exact add_right_cancel hvv
    have hb : (u.2 : 𝔽 p n) = (u'.2 : 𝔽 p n) := by
      calc
        (u.2 : 𝔽 p n) = shift u + (u.1 : 𝔽 p n) := by
          dsimp only [shift]
          abel
        _ = shift u' + (u'.1 : 𝔽 p n) := by rw [hs, ha]
        _ = (u'.2 : 𝔽 p n) := by
          dsimp only [shift]
          abel
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  simpa only [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq, D] using
    Nat.card_le_card_of_injective F hF

private theorem sum_growth {p n k : ℕ} [Fact p.Prime]
    (T : Set (𝔽 p n)) (hT : Nat.card (𝔽 p n) ≤ k * T.ncard) :
    ∀ (m : ℕ) (A : Fin m → Set (𝔽 p n)), (∀ i, Green26.IsCube (A i)) →
      ∀ S : Set (𝔽 p n), Nat.card (𝔽 p n) ≤ k * S.ncard →
        (∀ x ∈ T, x ∉ S + ∑ i, A i) →
        Nat.card (𝔽 p n) * m + (k * k * p) * S.ncard ≤
          (k * k * p) * (S + ∑ i, A i).ncard := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let N := Nat.card (𝔽 p n)
  let K := k * k * p
  intro m
  induction m with
  | zero =>
      intro A hA S hS hST
      simp
  | succ m ih =>
      intro A hA S hS hST
      let B : Fin m → Set (𝔽 p n) := fun i => A i.succ
      let S' := S + A 0
      have hsum : S + (∑ i, A i) = S' + ∑ i, B i := by
        rw [Fin.sum_univ_succ, ← add_assoc]
      have hST' : ∀ x ∈ T, x ∉ S' + ∑ i, B i := by
        rw [← hsum]
        exact hST
      have hsub : S ⊆ S' := Set.subset_add_left S (cube_zero (hA 0))
      have hzero : (0 : 𝔽 p n) ∈ ∑ i, B i :=
        (Set.mem_fintype_sum B 0).2
          ⟨fun _ => 0, fun i => cube_zero (hA i.succ), by simp⟩
      have hd : ∀ x ∈ T, x ∉ S := by
        intro x hx hxs
        exact hST' x hx (Set.subset_add_left S' hzero (hsub hxs))
      let d := (S' \ S).ncard
      have hb : S.ncard * T.ncard ≤ N * (p * d) :=
        cube_boundary (hA 0) S T hd
      have hg : N ≤ K * d := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := 𝔽 p n))
        calc
          N * N ≤ (k * S.ncard) * (k * T.ncard) := Nat.mul_le_mul hS hT
          _ = (k * k) * (S.ncard * T.ncard) := by ring
          _ ≤ (k * k) * (N * (p * d)) := Nat.mul_le_mul_left _ hb
          _ = N * (K * d) := by
            dsimp only [K]
            ring
      have hc : d + S.ncard = S'.ncard := Set.ncard_sdiff_add_ncard_of_subset hsub
      have hstep : N + K * S.ncard ≤ K * S'.ncard := by
        calc
          _ ≤ K * d + K * S.ncard := Nat.add_le_add_right hg _
          _ = _ := by rw [← Nat.mul_add, hc]
      have hS' : N ≤ k * S'.ncard :=
        hS.trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard hsub))
      calc
        N * (m + 1) + K * S.ncard = N * m + (N + K * S.ncard) := by ring
        _ ≤ N * m + K * S'.ncard := Nat.add_le_add_left hstep _
        _ ≤ K * (S' + ∑ i, B i).ncard :=
          ih B (fun i => hA i.succ) S' hS' hST'
        _ = K * (S + ∑ i, A i).ncard := by rw [hsum]

private theorem amplify (p : ℕ) [Fact p.Prime]
    (hd : ∃ t k : ℕ, ∀ (n : ℕ) (A : Fin t → Set (𝔽 p n)),
      (∀ i, Green26.IsCube (A i)) →
      Nat.card (𝔽 p n) ≤ k * (∑ i, A i).ncard) :
    ∃ c, ∀ n, ∀ A : Fin c → Set (𝔽 p n),
      (∀ i, Green26.IsCube (A i)) → ∑ i, A i = univ := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨t, k, hd⟩ := hd
  let K := k * k * p
  let m := K + 1
  refine ⟨t + (m + t), ?_⟩
  intro n A hA
  let N := Nat.card (𝔽 p n)
  let L : Fin t → Set (𝔽 p n) := fun i => A (Fin.castAdd (m + t) i)
  let R : Fin (m + t) → Set (𝔽 p n) := fun i => A (Fin.natAdd t i)
  let M : Fin m → Set (𝔽 p n) := fun i => R (Fin.castAdd t i)
  let U : Fin t → Set (𝔽 p n) := fun i => R (Fin.natAdd m i)
  let S := ∑ i, L i
  let V := ∑ i, U i
  have hsum : (∑ i, A i) = (S + ∑ i, M i) + V := by
    calc
      ∑ i, A i = S + ∑ i, R i := Fin.sum_univ_add (a := t) (b := m + t) A
      _ = S + ((∑ i, M i) + V) :=
        congrArg (fun X : Set (𝔽 p n) => S + X) (Fin.sum_univ_add (a := m) (b := t) R)
      _ = _ := (add_assoc _ _ _).symm
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_contra hx
  let T : Set (𝔽 p n) := (fun y : 𝔽 p n => x - y) '' V
  have hcard : T.ncard = V.ncard := by
    apply Set.ncard_image_of_injective
    intro a b h
    change x - a = x - b at h
    calc
      a = x - (x - a) := by abel
      _ = x - (x - b) := by rw [h]
      _ = b := by abel
  have hS : N ≤ k * S.ncard := hd n L (fun i => hA (Fin.castAdd (m + t) i))
  have hT : N ≤ k * T.ncard := by
    rw [hcard]
    exact hd n U (fun i => hA (Fin.natAdd t (Fin.natAdd m i)))
  have hST : ∀ y ∈ T, y ∉ S + ∑ i, M i := by
    intro y hy hys
    change y ∈ (fun v : 𝔽 p n => x - v) '' V at hy
    obtain ⟨v, hv, he⟩ := hy
    change x - v = y at he
    apply hx
    rw [hsum]
    refine Set.mem_add.mpr ⟨y, hys, v, hv, ?_⟩
    calc
      y + v = (x - v) + v := congrArg (fun a : 𝔽 p n => a + v) he.symm
      _ = x := sub_add_cancel x v
  have hbound : N * m ≤ K * N := by
    calc
      N * m ≤ N * m + K * S.ncard := Nat.le_add_right _ _
      _ ≤ K * (S + ∑ i, M i).ncard :=
        sum_growth T hT m M (fun i => hA (Fin.natAdd t (Fin.castAdd t i))) S hS hST
      _ ≤ K * N := Nat.mul_le_mul_left _ (Set.ncard_le_card _)
  rw [Nat.mul_comm K N] at hbound
  have hm : m ≤ K := Nat.le_of_mul_le_mul_left hbound (Nat.card_pos (α := 𝔽 p n))
  exact Nat.not_add_one_le_self K hm

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
    ∃ t k : ℕ, ∀ (n : ℕ) (A : Fin t → Set (𝔽 p n)),
      (∀ i, Green26.IsCube (A i)) →
      Nat.card (𝔽 p n) ≤ k * (∑ i, A i).ncard

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
    ∃ t k : ℕ, ∀ (n : ℕ) (A : Fin t → Set (𝔽 p n)),
      (∀ i, Green26.IsCube (A i)) →
      Nat.card (𝔽 p n) ≤ k * (∑ i, A i).ncard

theorem main : H1 → H2 → type_of% @Green26.green_26.variants.open := by
  intro h₁ h₂ p hp
  letI : Fact p.Prime := hp
  rcases hp.out.eq_two_or_odd with htwo | hodd
  · subst p
    letI : NeZero (2 : ℕ) := ⟨by decide⟩
    refine ⟨1, ?_⟩
    intro n A hA
    rw [Fin.sum_univ_one]
    obtain ⟨φ, hφ⟩ := hA 0
    rw [hφ]
    apply Set.eq_univ_iff_forall.mpr
    intro x
    refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
    intro i
    let a := (φ.symm x) i
    change a = 0 ∨ a = 1
    have ha := ZMod.val_lt a
    rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
    · exact Or.inl (by simpa [h] using (ZMod.natCast_zmod_val a).symm)
    · exact Or.inr (by simpa [h] using (ZMod.natCast_zmod_val a).symm)
  · have hmod : p % 4 % 2 = 1 :=
      (Nat.mod_mod_of_dvd p (show 2 ∣ 4 from ⟨2, rfl⟩)).trans hodd
    have hlt : p % 4 < 4 := Nat.mod_lt _ (by decide)
    rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with
      h | h | h | h
    · simp [h] at hmod
    · exact amplify p (h₁ p h)
    · simp [h] at hmod
    · exact amplify p (h₂ p h)

end OMA.R_Green26_green_26_variants_open_R2
