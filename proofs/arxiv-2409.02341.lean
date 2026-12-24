import OMAStatements.S_arxiv_2409_02341
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2409_02341 Polynomial

theorem step (n : ℕ) (L : (Fin n → ℤ) → ℕ) (f a rs β) : kostantAux n L (f+1) (a :: rs) β =
    kostantAux n L f rs β + X ^ L a * kostantAux n L f (a :: rs) (β - a) := by
  rw [kostantAux]

theorem neg0 (n : ℕ) (L : (Fin n → ℤ) → ℕ) : ∀ f rs β, (∀ r ∈ rs, 1 ≤ rootWt n r) → rootWt n β < 0 →
    kostantAux n L f rs β = 0 := by
  intro f
  induction f with
  | zero =>
    intro rs β _ hb
    cases rs with
    | nil =>
      have : β ≠ 0 := by rintro rfl; simp at hb
      simp [kostantAux, this]
    | cons a rs => simp [kostantAux]
  | succ f ih =>
    intro rs β h hb
    cases rs with
    | nil =>
      have : β ≠ 0 := by rintro rfl; simp at hb
      simp [kostantAux, this]
    | cons a rs =>
      have ha := h a (by simp)
      rw [kostantAux, ih rs β (fun r hr => h r (by simp [hr])) hb,
        ih (a :: rs) (β - a) h (by rw [map_sub]; omega)]
      simp

theorem stab (n : ℕ) (L : (Fin n → ℤ) → ℕ) : ∀ f rs β, (∀ r ∈ rs, 1 ≤ rootWt n r) →
    (rootWt n β).toNat + rs.length ≤ f → kostantAux n L (f+1) rs β = kostantAux n L f rs β := by
  intro f
  induction f with
  | zero =>
    intro rs β _ hf
    cases rs with
    | nil => simp [kostantAux]
    | cons a rs => simp at hf
  | succ f ih =>
    intro rs β h hf
    cases rs with
    | nil => simp [kostantAux]
    | cons a rs =>
      have ha := h a (by simp)
      have h' : ∀ r ∈ rs, 1 ≤ rootWt n r := fun r hr => h r (by simp [hr])
      simp only [List.length_cons] at hf
      rw [step n L (f+1), step n L f a rs β, ih rs β h' (by omega)]
      by_cases hb : rootWt n (β - a) < 0
      · rw [neg0 n L _ _ _ h hb, neg0 n L _ _ _ h hb]
      · rw [ih (a :: rs) (β - a) h (by rw [map_sub] at hb ⊢; simp only [List.length_cons]; omega)]

theorem stab' (n : ℕ) (L : (Fin n → ℤ) → ℕ) (rs β) (h : ∀ r ∈ rs, 1 ≤ rootWt n r) (f g : ℕ)
    (hf : (rootWt n β).toNat + rs.length ≤ f) (hg : f ≤ g) :
    kostantAux n L g rs β = kostantAux n L f rs β := by
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ g hg ih => rw [stab n L g rs β h (by omega), ih]

theorem inv (n : ℕ) (L : (Fin n → ℤ) → ℕ) (α : Fin n → ℤ) (rs : List (Fin n → ℤ)) (β : Fin n → ℤ)
    (h : ∀ r ∈ α :: rs, 1 ≤ rootWt n r) :
    kostant n L (α :: rs) β - X ^ L α * kostant n L (α :: rs) (β - α) = kostant n L rs β := by
  have ha := h α (by simp)
  have e : kostant n L (α :: rs) β = kostant n L rs β +
      X ^ L α * kostantAux n L ((rootWt n β).toNat + rs.length + 1) (α :: rs) (β - α) := by
    unfold kostant
    rw [List.length_cons, ← add_assoc, kostantAux]
  have e2 : kostantAux n L ((rootWt n β).toNat + rs.length + 1) (α :: rs) (β - α)
      = kostant n L (α :: rs) (β - α) := by
    unfold kostant
    by_cases hb : rootWt n (β - α) < 0
    · rw [neg0 n L _ _ _ h hb, neg0 n L _ _ _ h hb]
    · have h1 : (rootWt n (β-α)).toNat + (α :: rs).length ≤ (rootWt n β).toNat + rs.length + 1 := by
        rw [map_sub] at hb ⊢; simp only [List.length_cons]; omega
      rw [stab' n L _ _ h _ _ le_rfl h1, stab' n L _ _ h _ ((rootWt n (β - α)).toNat + (α :: rs).length + 1) le_rfl (by omega)]
  rw [e, e2]; ring

theorem rw_basis (n : ℕ) (i : Fin n) : rootWt n (basisVec n i) = 2 * ((n:ℤ) - i.1) + 1 := by
  show ∑ k : Fin n, (2 * ((n : ℤ) - (k.1 : ℤ)) + 1) * basisVec n i k = _
  simp [basisVec]

theorem ws_basis (n : ℕ) (i : Fin n) : weightSum n (basisVec n i) = 1 := by
  show ∑ k : Fin n, basisVec n i k = 1
  simp [basisVec]

theorem memA (n : ℕ) (a) (h : a ∈ posRootsA n) : ∃ i j : Fin n, i < j ∧ a = basisVec n i - basisVec n j := by
  simp only [posRootsA, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨i, _, j, ⟨_, hij⟩, rfl⟩ := h
  exact ⟨i, j, hij, rfl⟩

theorem memD (n : ℕ) (a) (h : a ∈ posRootsDNonA n) : ∃ i j : Fin n, a = basisVec n i + basisVec n j := by
  simp only [posRootsDNonA, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨i, _, j, ⟨_, hij⟩, rfl⟩ := h
  exact ⟨i, j, rfl⟩

theorem memC (n : ℕ) (a) (h : a ∈ posRootsCNonA n) : ∃ i j : Fin n, a = basisVec n i + basisVec n j := by
  unfold posRootsCNonA at h
  rcases List.mem_append.1 h with h | h
  · exact memD n a h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
    exact ⟨i, i, two_smul ℤ _⟩

theorem memB (n : ℕ) (a) (h : a ∈ posRootsBNonA n) :
    (∃ i j : Fin n, a = basisVec n i + basisVec n j) ∨ ∃ i, a = basisVec n i := by
  unfold posRootsBNonA at h
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (memD n a h)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨i, rfl⟩

theorem pos (n : ℕ) (rs : List (Fin n → ℤ))
    (h : rs = posRootsC n ∨ rs = posRootsD n ∨ rs = posRootsB n) : ∀ α ∈ rs, 1 ≤ rootWt n α := by
  have A : ∀ a ∈ posRootsA n, 1 ≤ rootWt n a := by
    intro a ha
    obtain ⟨i, j, hij, rfl⟩ := memA n a ha
    have : i.1 < j.1 := hij
    rw [map_sub, rw_basis, rw_basis]; omega
  have D : ∀ i j : Fin n, 1 ≤ rootWt n (basisVec n i + basisVec n j) := by
    intro i j
    have := i.2
    have := j.2
    rw [map_add, rw_basis, rw_basis]; omega
  intro a ha
  rcases h with rfl | rfl | rfl <;> rcases List.mem_append.1 ha with ha | ha
  · exact A a ha
  · obtain ⟨i, j, rfl⟩ := memC n a ha; exact D i j
  · exact A a ha
  · obtain ⟨i, j, rfl⟩ := memD n a ha; exact D i j
  · exact A a ha
  · rcases memB n a ha with ⟨i, j, rfl⟩ | ⟨i, rfl⟩
    · exact D i j
    · have := i.2
      rw [rw_basis]; omega

theorem scale (n : ℕ) (L1 L2 : (Fin n → ℤ) → ℕ) : ∀ f rs β,
    (∀ r ∈ rs, (weightSum n r = 0 ∧ L1 r = L2 r) ∨ (weightSum n r = 2 ∧ L1 r = L2 r + 1)) →
    ((2 ∣ weightSum n β ∧ 0 ≤ weightSum n β) →
      kostantAux n L1 f rs β = X ^ (weightSum n β / 2).toNat * kostantAux n L2 f rs β) ∧
    (¬ (2 ∣ weightSum n β ∧ 0 ≤ weightSum n β) →
      kostantAux n L1 f rs β = 0 ∧ kostantAux n L2 f rs β = 0) := by
  have base : ∀ (f : ℕ) (β : Fin n → ℤ),
    ((2 ∣ weightSum n β ∧ 0 ≤ weightSum n β) →
      kostantAux n L1 f [] β = X ^ (weightSum n β / 2).toNat * kostantAux n L2 f [] β) ∧
    (¬ (2 ∣ weightSum n β ∧ 0 ≤ weightSum n β) →
      kostantAux n L1 f [] β = 0 ∧ kostantAux n L2 f [] β = 0) := by
    intro f β
    by_cases hb : β = 0
    · subst hb; simp [kostantAux]
    · simp [kostantAux, hb]
  intro f
  induction f with
  | zero =>
    intro rs β _
    cases rs with
    | nil => exact base _ _
    | cons a rs => simp [kostantAux]
  | succ f ih =>
    intro rs β h
    cases rs with
    | nil => exact base _ _
    | cons a rs =>
      have h1 := ih rs β (fun r hr => h r (by simp [hr]))
      have h2 := ih (a :: rs) (β - a) h
      rw [map_sub] at h2
      simp only [kostantAux]
      rcases h a (by simp) with ⟨hw, hL⟩ | ⟨hw, hL⟩
      · rw [hw, sub_zero] at h2
        constructor
        · intro c
          rw [h1.1 c, h2.1 c, hL]; ring
        · intro c
          simp [(h1.2 c).1, (h1.2 c).2, (h2.2 c).1, (h2.2 c).2]
      · rw [hw] at h2
        constructor
        · intro c
          rw [h1.1 c]
          by_cases c2 : 2 ≤ weightSum n β
          · rw [h2.1 (by omega), hL]
            have : (weightSum n β / 2).toNat = ((weightSum n β - 2) / 2).toNat + 1 := by omega
            rw [this]; ring
          · have := h2.2 (by omega)
            rw [this.1, this.2]; ring
        · intro c
          have := h2.2 (by omega)
          simp [(h1.2 c).1, (h1.2 c).2, this.1, this.2]

def g (n : ℕ) (L : (Fin n → ℤ) → ℕ) : ℕ → List (Fin n → ℤ) → (Fin n → ℤ) → List ℕ
  | _, [], β => if β = 0 then [0] else []
  | 0, _ :: _, _ => []
  | fuel + 1, α :: rs, β => g n L fuel rs β ++ (g n L fuel (α :: rs) (β - α)).map (· + L α)

noncomputable def S (l : List ℕ) : Polynomial ℤ := (l.map (fun k => X ^ k)).sum

theorem Sapp (a b : List ℕ) : S (a ++ b) = S a + S b := by simp [S]

theorem Smap (a : List ℕ) (m : ℕ) : S (a.map (· + m)) = X ^ m * S a := by
  induction a with
  | nil => simp [S]
  | cons x a ih =>
    simp only [S, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, pow_add]; ring

theorem gS (n : ℕ) (L : (Fin n → ℤ) → ℕ) : ∀ f rs β, kostantAux n L f rs β = S (g n L f rs β) := by
  intro f
  induction f with
  | zero =>
    intro rs β
    cases rs with
    | nil => by_cases h : β = 0 <;> simp [kostantAux, g, h, S]
    | cons a rs => simp [kostantAux, g, S]
  | succ f ih =>
    intro rs β
    cases rs with
    | nil => by_cases h : β = 0 <;> simp [kostantAux, g, h, S]
    | cons a rs => simp only [kostantAux, g, Sapp, Smap, ih]

theorem two (rs ρ L) (lam mu β1 β2 : Fin 2 → ℤ) (l : List ℕ)
    (h1 : (fun i => lam i + ρ i - mu i - ρ i) = β1)
    (h2 : (fun i => lam (Equiv.swap 0 1 i) + ρ (Equiv.swap 0 1 i) - mu i - ρ i) = β2)
    (h : (g 2 L ((rootWt 2 β1).toNat + rs.length + 1) rs β1).Perm
      (g 2 L ((rootWt 2 β2).toNat + rs.length + 1) rs β2 ++ l)) :
    stableKL 2 rs ρ L lam mu = S l := by
  unfold stableKL
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  rw [Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide)]
  simp only [Equiv.Perm.one_apply, h1, h2, Units.val_one, Units.val_neg, one_smul, neg_smul]
  unfold kostant
  rw [gS, gS]
  have := (h.map (fun k => (X : Polynomial ℤ) ^ k)).sum_eq
  change S _ = S _ at this
  rw [this, Sapp]; ring

end OMA_H_S

open OMA.S_arxiv_2409_02341 OMA_H_S Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02341.main := by
  show MainClaim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n rs h
    exact ⟨pos n rs h, fun L α rs' β h' => inv n L α rs' β h'⟩
  · intro n w v
    have phi : ∀ u : Fin n → ℤ, phiAut n (AddMonoidAlgebra.single u 1)
        = AddMonoidAlgebra.single u (LaurentPolynomial.T (weightSum n u)) := by
      intro u
      simp [phiAut, AddMonoidAlgebra.lift_single]
    have perm : ∀ (u : Fin n → ℤ) (c : LaurentPolynomial ℤ), permAct n w (AddMonoidAlgebra.single u c)
        = AddMonoidAlgebra.single (fun i => u (w i)) c := by
      intro u c
      simp [permAct, AddMonoidAlgebra.domCongr_single]
      rfl
    have wp : weightSum n (fun i => v (w i)) = weightSum n v := Equiv.sum_comp w v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [perm, phi, phi, perm, wp]
    · rw [phi, wp]
    · intro a ha
      obtain ⟨i, j, _, rfl⟩ := memA n a ha
      rw [phi, map_sub, ws_basis, ws_basis, sub_self, LaurentPolynomial.T_zero]
    · intro a ha
      obtain ⟨i, j, rfl⟩ := memC n a ha
      rw [phi, map_add, ws_basis, ws_basis]; rfl
    · intro a ha
      obtain ⟨i, j, rfl⟩ := memD n a ha
      rw [phi, map_add, ws_basis, ws_basis]; rfl
  · intro n rs ρ h lam mu
    constructor
    · intro k
      constructor <;>
      · unfold stableKL
        refine Finset.sum_congr rfl (fun w _ => ?_)
        congr 2
        funext i; ring
    · have hr : ∀ r ∈ rs, (weightSum n r = 0 ∧ weightConst n r = weightLA n r) ∨
          (weightSum n r = 2 ∧ weightConst n r = weightLA n r + 1) := by
        intro r hr
        have : r ∈ posRootsA n ∨ ∃ i j : Fin n, r = basisVec n i + basisVec n j := by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases List.mem_append.1 hr with hr | hr
          · exact Or.inl hr
          · exact Or.inr (memC n r hr)
          · exact Or.inl hr
          · exact Or.inr (memD n r hr)
        by_cases hA : r ∈ posRootsA n
        · left
          obtain ⟨i, j, _, e⟩ := memA n r hA
          refine ⟨?_, by simp [weightConst, weightLA, hA]⟩
          rw [e, map_sub, ws_basis, ws_basis, sub_self]
        · right
          rcases this with h' | ⟨i, j, e⟩
          · exact absurd h' hA
          refine ⟨?_, by simp [weightConst, weightLA, hA]⟩
          rw [e, map_add, ws_basis, ws_basis]; rfl
      have hw : ∀ w : Equiv.Perm (Fin n), weightSum n (fun i => lam (w i) + ρ (w i) - mu i - ρ i)
          = weightSum n lam - weightSum n mu := by
        intro w
        show ∑ i, (lam (w i) + ρ (w i) - mu i - ρ i) = ∑ i, lam i - ∑ i, mu i
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Equiv.sum_comp w lam, Equiv.sum_comp w ρ]
        ring
      split_ifs with c
      · unfold stableKL
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [mul_smul_comm]
        congr 1
        unfold kostant
        rw [(scale n _ _ _ rs _ hr).1 (by rw [hw]; exact c), hw]
      · constructor <;>
        · unfold stableKL
          refine Finset.sum_eq_zero (fun w _ => ?_)
          unfold kostant
          have := (scale n _ _ ((rootWt n (fun i => lam (w i) + ρ (w i) - mu i - ρ i)).toNat + rs.length + 1) rs
            (fun i => lam (w i) + ρ (w i) - mu i - ρ i) hr).2 (by rw [hw]; exact c)
          first
            | rw [this.1, smul_zero]
            | rw [this.2, smul_zero]
  · have C : posRootsC 2 = [![1,-1], ![1,1], ![2,0], ![0,2]] := by decide
    have B : posRootsB 2 = [![1,-1], ![1,1], ![1,0], ![0,1]] := by decide
    have a : stableKL 2 (posRootsC 2) (rhoC 2) (weightLA 2) ![2, 0] ![0, 0] = S [0,1,2] :=
      two _ _ _ _ _ ![2,0] ![-1,3] _ (by decide) (by decide) (by rw [C]; decide)
    have b : stableKL 2 (posRootsC 2) (rhoC 2) (weightConst 2) ![2, 0] ![0, 0] = S [1,2,3] :=
      two _ _ _ _ _ ![2,0] ![-1,3] _ (by decide) (by decide) (by rw [C]; decide)
    have c : stableKL 2 (posRootsB 2) (rhoD 2) (weightLA 2) ![2, 0] ![0, 0] = S [0,1,1,2] :=
      two _ _ _ _ _ ![2,0] ![-1,3] _ (by decide) (by decide) (by rw [B]; decide)
    have d : stableKL 2 (posRootsB 2) (rhoD 2) (weightConst 2) ![2, 0] ![0, 0] = S [2,2,3,4] :=
      two _ _ _ _ _ ![2,0] ![-1,3] _ (by decide) (by decide) (by rw [B]; decide)
    rw [a, b, c, d]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [S]; ring
    · simp [S]; ring
    · simp [S]; ring
    · simp [S]; ring
    · intro k h
      have := congrArg (Polynomial.eval (-1)) h
      simp [S] at this
