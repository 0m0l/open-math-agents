import OMAStatements.S_mo_275215
import Mathlib
open MvPolynomial
namespace OMA.Aux275215
universe u

structure GrData (k : Type u) [Field k] (n d : ℕ) (A : Type u) [CommRing A] where
  κ : k →+* A
  F : ℕ → Ideal A
  s : ℕ → A → MvPolynomial (Fin n) k
  F0 : F 0 = ⊤
  anti : ∀ i, F (i+1) ≤ F i
  mulF : ∀ {i j : ℕ} {a b : A}, a ∈ F i → b ∈ F j → a*b ∈ F (i+j)
  sep : ∀ a, (∀ i, a ∈ F i) → a = 0
  compl : ∀ a : ℕ → A, (∀ i, a (i+1) - a i ∈ F i) → ∃ L, ∀ i, L - a i ∈ F i
  sadd : ∀ {j : ℕ} {a b : A}, a ∈ F j → b ∈ F j → s j (a+b) = s j a + s j b
  smul : ∀ {i j : ℕ} {a b : A}, a ∈ F i → b ∈ F j → s (i+j) (a*b) = s i a * s j b
  szero : ∀ {j : ℕ} {a : A}, a ∈ F j → (s j a = 0 ↔ a ∈ F (j+1))
  shom : ∀ {j : ℕ} {a : A}, a ∈ F j → (s j a).IsHomogeneous (j*d)
  ssurj : ∀ {j : ℕ} {f : MvPolynomial (Fin n) k}, f.IsHomogeneous (j*d) → ∃ a ∈ F j, s j a = f
  sC : ∀ c, s 0 (κ c) = C c

namespace GrData
variable {k : Type u} [Field k] {n d : ℕ} {A : Type u} [CommRing A] (G : GrData k n d A)

lemma antile {i j : ℕ} (h : i ≤ j) : G.F j ≤ G.F i := antitone_nat_of_succ_le G.anti h

lemma mem_le {i j : ℕ} {a : A} (ha : a ∈ G.F j) (h : i ≤ j) : a ∈ G.F i := G.antile h ha

lemma s0 (j : ℕ) : G.s j 0 = 0 := (G.szero (Ideal.zero_mem _)).2 (Ideal.zero_mem _)

lemma sneg {j : ℕ} {a : A} (ha : a ∈ G.F j) : G.s j (-a) = - G.s j a := by
  have := G.sadd ha (neg_mem ha)
  rw [add_neg_cancel, s0] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma ssub {j : ℕ} {a b : A} (ha : a ∈ G.F j) (hb : b ∈ G.F j) :
    G.s j (a-b) = G.s j a - G.s j b := by
  rw [sub_eq_add_neg, G.sadd ha (neg_mem hb), G.sneg hb, sub_eq_add_neg]

lemma s1 : G.s 0 1 = 1 := by simpa using G.sC 1

lemma mem0 (a : A) : a ∈ G.F 0 := by rw [G.F0]; trivial

lemma powF {a : A} {i : ℕ} (ha : a ∈ G.F i) (m : ℕ) :
    a^m ∈ G.F (m*i) ∧ G.s (m*i) (a^m) = (G.s i a)^m := by
  induction m with
  | zero => simp [G.mem0, G.s1]
  | succ m ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ⟨G.mulF ih.1 ha, by rw [G.smul ih.1 ha, ih.2]⟩

lemma cancel {a b : A} {i N : ℕ} (hb : b ∈ G.F i) (hs : G.s i b ≠ 0) (h : a*b ∈ G.F (N+i)) :
    a ∈ G.F N := by
  have : ∀ j ≤ N, a ∈ G.F j := by
    intro j
    induction j with
    | zero => intro _; exact G.mem0 a
    | succ j ih =>
      intro hj
      have ha := ih (by omega)
      refine (G.szero ha).1 ?_
      have h2 := G.smul ha hb
      have h3 : G.s (j+i) (a*b) = 0 := (G.szero (G.mulF ha hb)).2 (G.mem_le h (by omega))
      rw [h3] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_right hs
  exact this N le_rfl

lemma ex_order {a : A} (ha : a ≠ 0) : ∃ j, a ∈ G.F j ∧ G.s j a ≠ 0 := by
  by_contra hc
  push Not at hc
  refine ha (G.sep a fun i => ?_)
  induction i with
  | zero => exact G.mem0 a
  | succ i ih => exact (G.szero ih).1 (hc i ih)

include G in
lemma isDomain : IsDomain A := by
  have : Nontrivial A := ⟨⟨1, 0, fun h => by
    have := G.s1; rw [h, G.s0] at this; exact zero_ne_one this⟩⟩
  have : NoZeroDivisors A := ⟨fun {a b} hab => by
    by_contra hc
    push Not at hc
    obtain ⟨i, hi, hi'⟩ := G.ex_order hc.1
    obtain ⟨j, hj, hj'⟩ := G.ex_order hc.2
    have := G.smul hi hj
    rw [hab, G.s0] at this
    exact (mul_ne_zero hi' hj') this.symm⟩
  exact NoZeroDivisors.to_isDomain A

end GrData

abbrev Ex (n : ℕ) := Fin n →₀ ℕ

lemma exch_ind {n d : ℕ} (i0 : Fin n) (P : Ex n → Prop) (hb : P (Finsupp.single i0 d))
    (hs : ∀ (α α' : Ex n) (m : Fin n), α.degree = d → α'.degree = d → m ≠ i0 →
      α + Finsupp.single i0 1 = α' + Finsupp.single m 1 → P α' → P α) :
    ∀ α : Ex n, α.degree = d → P α := by
  have key : ∀ (t : ℕ) (α : Ex n), α.degree = d → α i0 + t = d → P α := by
    intro t
    induction t with
    | zero =>
      intro α h1 h2
      have : α = Finsupp.single i0 d := by
        have hle : Finsupp.single i0 d ≤ α := by
          rw [Finsupp.single_le_iff]; omega
        obtain ⟨γ, rfl⟩ := exists_add_of_le hle
        have : γ.degree = 0 := by
          rw [map_add, Finsupp.degree_single] at h1; omega
        rw [Finsupp.degree_eq_zero_iff] at this
        simp [this]
      rw [this]; exact hb
    | succ t ih =>
      intro α h1 h2
      have : ∃ m, m ≠ i0 ∧ 0 < α m := by
        by_contra hc
        push Not at hc
        have : α = Finsupp.single i0 (α i0) := by
          ext m
          by_cases hm : m = i0
          · subst hm; simp
          · have := hc m hm
            rw [Finsupp.single_eq_of_ne hm]; omega
        rw [this, Finsupp.degree_single] at h1
        omega
      obtain ⟨m, hm, hm2⟩ := this
      have hle : Finsupp.single m 1 ≤ α := by rw [Finsupp.single_le_iff]; omega
      obtain ⟨γ, hγ⟩ := exists_add_of_le hle
      have hd : (γ + Finsupp.single i0 1).degree = d := by
        rw [hγ, map_add, Finsupp.degree_single] at h1
        rw [map_add, Finsupp.degree_single]; omega
      refine hs α (γ + Finsupp.single i0 1) m h1 hd hm ?_ (ih _ hd ?_)
      · rw [hγ]; abel
      · have : α i0 = γ i0 := by rw [hγ]; simp [Finsupp.single_eq_of_ne hm.symm]
        simp; omega
  intro α h
  have : α i0 ≤ d := h ▸ Finsupp.le_degree i0 α
  exact key (d - α i0) α h (by omega)

namespace GrData
variable {k : Type u} [Field k] {n d : ℕ} {A : Type u} [CommRing A] (G : GrData k n d A)

def Good (j : ℕ) (y : Ex n → A) : Prop :=
  (∀ α, α.degree = d → y α ∈ G.F 1 ∧ G.s 1 (y α) = monomial α 1) ∧
  ∀ α β γ δ, α.degree = d → β.degree = d → γ.degree = d → δ.degree = d →
    α + β = γ + δ → y α * y β - y γ * y δ ∈ G.F (j+2)

noncomputable def um (d : ℕ) (i0 m : Fin n) : Ex n := Finsupp.single i0 (d-1) + Finsupp.single m 1

lemma um_deg (hd : 0 < d) (i0 m : Fin n) : (um d i0 m).degree = d := by
  simp only [um, map_add, Finsupp.degree_single]; omega

lemma um_self (hd : 0 < d) (i0 : Fin n) : um d i0 i0 = Finsupp.single i0 d := by
  rw [um, ← Finsupp.single_add]; congr 1; omega

lemma um_rel (hd : 0 < d) (i0 m : Fin n) {α α' : Ex n}
    (h : α + Finsupp.single i0 1 = α' + Finsupp.single m 1) :
    α + Finsupp.single i0 d = α' + um d i0 m := by
  have : Finsupp.single i0 d = Finsupp.single i0 (d-1) + Finsupp.single i0 1 := by
    rw [← Finsupp.single_add]; congr 1; omega
  rw [this, um, add_left_comm, h]; abel

/-- product of the basic elements -/
noncomputable def U (d : ℕ) (i0 : Fin n) (y : Ex n → A) (α : Ex n) : A := ∏ m, y (um d i0 m) ^ α m

lemma U_add (i0 : Fin n) (y : Ex n → A) (α β : Ex n) : U d i0 y (α+β) = U d i0 y α * U d i0 y β := by
  simp [U, pow_add, Finset.prod_mul_distrib]

lemma U_single (i0 : Fin n) (y : Ex n → A) (m : Fin n) (c : ℕ) :
    U d i0 y (Finsupp.single m c) = y (um d i0 m) ^ c := by
  rw [U, Finset.prod_eq_single m]
  · simp
  · intro b _ hb; rw [Finsupp.single_eq_of_ne hb]; simp
  · simp

lemma exch_step (hd : 0 < d) (i0 m : Fin n) (y : Ex n → A) {α α' : Ex n}
    (h : α + Finsupp.single i0 1 = α' + Finsupp.single m 1) :
    U d i0 y α * y (Finsupp.single i0 d) = U d i0 y α' * y (um d i0 m) := by
  have := congrArg (U d i0 y) h
  rw [U_add, U_add, U_single, U_single, um_self hd, pow_one, pow_one] at this
  exact this

lemma zmem (hd : 0 < d) (i0 : Fin n) {j : ℕ} {y : Ex n → A} (hy : G.Good j y) :
    ∀ α : Ex n, α.degree = d →
      y α * y (Finsupp.single i0 d) ^ (d-1) - U d i0 y α ∈ G.F (j+d) := by
  have hb : (Finsupp.single i0 d : Ex n).degree = d := Finsupp.degree_single _ _
  refine exch_ind i0 _ ?_ ?_
  · rw [U_single, um_self hd, ← pow_succ', Nat.sub_add_cancel hd, sub_self]; exact zero_mem _
  · intro α α' m h1 h2 _ h3 ih
    have hyb := hy.1 _ hb
    refine G.cancel (i := 1) hyb.1 (by rw [hyb.2]; simp) ?_
    have hr := hy.2 _ _ _ _ h1 hb h2 (um_deg hd i0 m) (um_rel hd i0 m h3)
    have e : (y α * y (Finsupp.single i0 d) ^ (d-1) - U d i0 y α) * y (Finsupp.single i0 d)
      = (y α * y (Finsupp.single i0 d) - y α' * y (um d i0 m)) * y (Finsupp.single i0 d) ^ (d-1)
       + (y α' * y (Finsupp.single i0 d) ^ (d-1) - U d i0 y α') * y (um d i0 m) := by
      linear_combination - exch_step hd i0 m y h3
    rw [e]
    refine add_mem ?_ ?_
    · refine G.mem_le (G.mulF hr (G.powF hyb.1 (d-1)).1) (by omega)
    · exact G.mulF ih (hy.1 _ (um_deg hd i0 m)).1

end GrData
end OMA.Aux275215
namespace OMA.Aux275215

lemma affine_ext {k : Type u} [Field k] {n d : ℕ} (hd : 0 < d) (l : Fin n) (θ ν : Ex n) (hl : θ l ≤ ν l)
    (e : Ex n → k)
    (hA : ∀ α β γ δ : Ex n, α.degree = d → β.degree = d → γ.degree = d → δ.degree = d →
      α + β = γ + δ → ¬ θ ≤ ν + (α + β) → e α + e β = e γ + e δ) :
    ∃ L : Ex n → k, (∀ α β γ δ : Ex n, α + β = γ + δ → L α + L β = L γ + L δ) ∧
      ∀ α : Ex n, α.degree = d → ¬ θ ≤ ν + α → e α = L α := by
  set c := e (Finsupp.single l d) with hc
  let L : Ex n → k := fun α => c + ∑ m, (α m : k) * (e (GrData.um d l m) - c)
  have hL : ∀ α β γ δ : Ex n, α + β = γ + δ → L α + L β = L γ + L δ := by
    intro α β γ δ h
    have key : ∀ α β : Ex n, L α + L β = c + c + ∑ m, ((α + β) m : k) * (e (GrData.um d l m) - c) := by
      intro α β
      simp only [L, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [key, key, h]
  have hself : e (GrData.um d l l) - c = 0 := by rw [GrData.um_self hd, hc, sub_self]
  have hs : ∀ (m : Fin n) (a : ℕ), ∑ x, ((Finsupp.single m a : Ex n) x : k) * (e (GrData.um d l x) - c)
      = a * (e (GrData.um d l m) - c) := by
    intro m a
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; rw [Finsupp.single_eq_of_ne hb]; simp
    · simp
  have hLb : L (Finsupp.single l d) = c := by
    simp only [L]; rw [hs, hself]; simp
  have hLu : ∀ m, L (GrData.um d l m) = e (GrData.um d l m) := by
    intro m
    have : ∑ x, ((GrData.um d l m) x : k) * (e (GrData.um d l x) - c) = e (GrData.um d l m) - c := by
      have : ∀ x, ((GrData.um d l m) x : k) * (e (GrData.um d l x) - c) =
        ((Finsupp.single l (d-1) : Ex n) x : k) * (e (GrData.um d l x) - c) +
        ((Finsupp.single m 1 : Ex n) x : k) * (e (GrData.um d l x) - c) := by
        intro x
        conv_lhs => rw [GrData.um]
        rw [Finsupp.add_apply, Nat.cast_add, add_mul]
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, hs, hs, hself]; simp
    simp only [L]; rw [this]; ring
  refine ⟨L, hL, ?_⟩
  refine exch_ind l _ ?_ ?_
  · intro _; rw [hLb]
  · intro α α' m h1 h2 hm h3 ih hθ
    have hrel := GrData.um_rel hd l m h3
    have hex : ∃ i, ν i + α i < θ i := by
      by_contra hcon
      push Not at hcon
      exact hθ fun i => hcon i
    obtain ⟨i, hi⟩ := hex
    have hil : i ≠ l := by rintro rfl; omega
    have hii := DFunLike.congr_fun h3 i
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hil] at hii
    have h4 := hA _ _ _ _ h1 (Finsupp.degree_single l d) h2 (GrData.um_deg hd l m) hrel (by
      intro hle
      have := hle i
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hil] at this
      omega)
    have h5 := ih (by
      intro hle
      have := hle i
      simp only [Finsupp.add_apply] at this
      omega)
    have h6 := hL _ _ _ _ hrel
    rw [hLb, hLu] at h6
    rw [← hc, h5] at h4
    exact add_right_cancel (h4.trans h6.symm)

lemma poly_corr {k : Type u} [Field k] {n d : ℕ} (hd : 0 < d) (i0 : Fin n) (j : ℕ)
    (Z : Ex n → MvPolynomial (Fin n) k)
    (hZ : ∀ α : Ex n, α.degree = d → (Z α).IsHomogeneous ((j+d)*d))
    (H : ∀ α β γ δ : Ex n, α.degree = d → β.degree = d → γ.degree = d → δ.degree = d →
      α + β = γ + δ → ∃ h, monomial (Finsupp.single i0 (d*(d-1))) (1:k) * h =
        monomial α 1 * Z β + monomial β 1 * Z α - (monomial γ 1 * Z δ + monomial δ 1 * Z γ)) :
    ∃ c : Ex n → MvPolynomial (Fin n) k,
      (∀ α : Ex n, α.degree = d → (c α).IsHomogeneous ((j+1)*d)) ∧
      ∀ α β γ δ : Ex n, α.degree = d → β.degree = d → γ.degree = d → δ.degree = d →
      α + β = γ + δ → monomial (Finsupp.single i0 (d*(d-1))) (1:k) *
        (monomial α 1 * c β + monomial β 1 * c α - (monomial γ 1 * c δ + monomial δ 1 * c γ)) =
        monomial α 1 * Z β + monomial β 1 * Z α - (monomial γ 1 * Z δ + monomial δ 1 * Z γ) := by
  classical
  let D : Ex n := Finsupp.equivFunOnFinite.symm fun _ => d
  let w : Ex n := Finsupp.single i0 (d*(d-1))
  let θ : Ex n := D + w
  have hwd : w.degree = d*(d-1) := Finsupp.degree_single _ _
  have hDα : ∀ α : Ex n, α.degree = d → α ≤ D := by
    intro α h i
    show α i ≤ d
    exact h ▸ Finsupp.le_degree i α
  let e : Ex n → Ex n → k := fun ν α => coeff (ν + α) (monomial D 1 * Z α)
  have hA : ∀ ν α β γ δ : Ex n, α.degree = d → β.degree = d → γ.degree = d → δ.degree = d →
      α + β = γ + δ → ¬ θ ≤ ν + (α + β) → e ν α + e ν β = e ν γ + e ν δ := by
    intro ν α β γ δ h1 h2 h3 h4 hab hθ
    obtain ⟨h, hh⟩ := H α β γ δ h1 h2 h3 h4 hab
    have hc := congrArg (fun p => coeff (ν + (α+β)) (monomial D (1:k) * p)) hh
    have key : ∀ α β : Ex n, coeff (ν + (α+β)) (monomial D (1:k) * (monomial α 1 * Z β)) = e ν β := by
      intro α β
      rw [mul_left_comm, show ν + (α+β) = α + (ν+β) by abel, coeff_monomial_mul, one_mul]
    simp only [mul_sub, mul_add, coeff_sub, coeff_add] at hc
    rw [key α β, show α + β = β + α by abel, key β α, show β + α = γ + δ by rw [← hab]; abel, key γ δ,
      show γ + δ = δ + γ by abel, key δ γ, show δ + γ = α + β by rw [hab]; abel,
      ← mul_assoc, monomial_mul, coeff_monomial_mul', if_neg hθ] at hc
    linear_combination -hc
  have hB : ∀ ν : Ex n, ν.degree = θ.degree + j*d → ∃ L : Ex n → k,
      (∀ α β γ δ : Ex n, α + β = γ + δ → L α + L β = L γ + L δ) ∧
      ∀ α : Ex n, α.degree = d → ¬ θ ≤ ν + α → e ν α = L α := by
    intro ν hν
    have : ∃ l, θ l ≤ ν l := by
      by_contra hc
      push Not at hc
      have : ν.degree < θ.degree := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        exact Finset.sum_lt_sum_of_nonempty ⟨i0, Finset.mem_univ _⟩ fun i _ => hc i
      omega
    obtain ⟨l, hl⟩ := this
    exact affine_ext hd l θ ν hl (e ν) (hA ν)
  choose! L hL1 hL2 using hB
  let T : Finset (Ex n) := Finset.finsuppAntidiag Finset.univ (θ.degree + j*d)
  have hT : ∀ ν, ν ∈ T ↔ ν.degree = θ.degree + j*d := by
    intro ν
    simp only [T, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    rw [Finsupp.degree_eq_sum ν]
  let c : Ex n → MvPolynomial (Fin n) k := fun α =>
    ∑ ν ∈ T, monomial (ν + α - θ) (e ν α - L ν α)
  let Λ : Ex n → MvPolynomial (Fin n) k := fun α => ∑ ν ∈ T, monomial (ν + α) (L ν α)
  have hdz : ∀ α : Ex n, α.degree = d → ∑ ν ∈ T, monomial (ν + α) (e ν α) = monomial D 1 * Z α := by
    intro α hα
    ext m
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases hm : ∃ ν ∈ T, ν + α = m
    · obtain ⟨ν, hν, rfl⟩ := hm
      rw [Finset.sum_eq_single ν]
      · simp [e]
      · intro b _ hb
        rw [if_neg]; intro h; exact hb (add_right_cancel h)
      · intro h; exact absurd hν h
    · rw [Finset.sum_eq_zero]
      · symm
        rw [coeff_monomial_mul']
        split_ifs with hDm
        · rw [one_mul]
          apply (hZ α hα).coeff_eq_zero
          intro hdeg
          apply hm
          have hαm : α ≤ m := (hDα α hα).trans hDm
          obtain ⟨ν, rfl⟩ := exists_add_of_le hαm
          refine ⟨ν, ?_, add_comm _ _⟩
          rw [hT]
          obtain ⟨p, hp⟩ := exists_add_of_le hDm
          rw [hp, add_tsub_cancel_left] at hdeg
          have h1 := congrArg Finsupp.degree hp
          rw [map_add, map_add] at h1
          have h2 : θ.degree = D.degree + d*(d-1) := by rw [← hwd]; exact map_add _ _ _
          have h3 : (j+d)*d = j*d + d*(d-1) + d := by
            obtain ⟨t, rfl⟩ : ∃ t, d = t+1 := ⟨d-1, by omega⟩
            simp; ring
          omega
        · rfl
      · intro ν hν
        rw [if_neg]; intro h; exact hm ⟨ν, hν, h⟩
  have hc : ∀ α : Ex n, α.degree = d → monomial θ 1 * c α = monomial D 1 * Z α - Λ α := by
    intro α hα
    rw [← hdz α hα, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [monomial_mul, one_mul, ← map_sub]
    by_cases hle : θ ≤ ν + α
    · rw [add_tsub_cancel_of_le hle]
    · rw [hL2 ν ((hT ν).1 hν) α hα hle, sub_self]; simp
  have hΛ : ∀ α β γ δ : Ex n, α + β = γ + δ →
      monomial α 1 * Λ β + monomial β 1 * Λ α = monomial γ 1 * Λ δ + monomial δ 1 * Λ γ := by
    intro α β γ δ h
    simp only [Λ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have := hL1 ν ((hT ν).1 hν) α β γ δ h
    simp only [monomial_mul, one_mul]
    rw [show α + (ν+β) = ν + (α+β) by abel, show β + (ν+α) = ν + (α+β) by abel,
      show γ + (ν+δ) = ν + (γ+δ) by abel, show δ + (ν+γ) = ν + (γ+δ) by abel, h,
      ← (monomial (ν+(γ+δ))).map_add, ← (monomial (ν+(γ+δ))).map_add, add_comm (L ν β), this, add_comm (L ν γ)]
  refine ⟨c, ?_, ?_⟩
  · intro α hα
    refine IsHomogeneous.sum _ _ _ fun ν hν => ?_
    by_cases hle : θ ≤ ν + α
    · refine isHomogeneous_monomial _ ?_
      obtain ⟨p, hp⟩ := exists_add_of_le hle
      rw [hp, add_tsub_cancel_left]
      have h1 := congrArg Finsupp.degree hp
      rw [map_add, map_add, (hT ν).1 hν, hα] at h1
      rw [add_mul, one_mul]; omega
    · rw [hL2 ν ((hT ν).1 hν) α hα hle, sub_self]; simp [isHomogeneous_zero]
  · intro α β γ δ h1 h2 h3 h4 hab
    have hD0 : (monomial D (1:k)) ≠ 0 := by simp
    apply mul_left_cancel₀ hD0
    rw [← mul_assoc, monomial_mul, one_mul]
    change monomial θ 1 * _ = _
    linear_combination monomial α 1 * hc β h2 + monomial β 1 * hc α h1 - monomial γ 1 * hc δ h4
      - monomial δ 1 * hc γ h3 - hΛ α β γ δ hab

namespace GrData
variable {k : Type u} [Field k] {n d : ℕ} {A : Type u} [CommRing A] (G : GrData k n d A)

lemma step (hd : 0 < d) (i0 : Fin n) {j : ℕ} (hj : 0 < j) {y : Ex n → A} (hy : G.Good j y) :
    ∃ y', G.Good (j+1) y' ∧ ∀ α, α.degree = d → y' α - y α ∈ G.F (j+1) := by
  have hb : (Finsupp.single i0 d : Ex n).degree = d := Finsupp.degree_single _ _
  set b : Ex n := Finsupp.single i0 d
  let z : Ex n → A := fun α => y α * y b ^ (d-1) - U d i0 y α
  have hz : ∀ α, α.degree = d → z α ∈ G.F (j+d) := G.zmem hd i0 hy
  have hU : ∀ α : Ex n, α.degree = d → U d i0 y α ∈ G.F d ∧
      G.s d (U d i0 y α) = monomial α 1 * monomial (Finsupp.single i0 (d*(d-1))) 1 := by
    intro α hα
    have hp := G.powF (hy.1 b hb).1 (d-1)
    have h1 := G.mulF (hy.1 α hα).1 hp.1
    have h2 := G.smul (hy.1 α hα).1 hp.1
    rw [mul_one, show 1 + (d-1) = d by omega] at h1 h2
    have h3 : U d i0 y α = y α * y b ^ (d-1) - z α := by simp [z]
    have h4 := hz α hα
    have h5 : z α ∈ G.F d := G.mem_le h4 (by omega)
    refine ⟨by rw [h3]; exact sub_mem h1 h5, ?_⟩
    rw [h3, G.ssub h1 h5, (G.szero h5).2 (G.mem_le h4 (by omega)), sub_zero, h2, (hy.1 α hα).2]
    congr 1
    rw [mul_one] at hp
    rw [hp.2, (hy.1 b hb).2, monomial_pow, one_pow, Finsupp.smul_single]
    congr 2
    simp [mul_comm]
  have key : ∀ α β γ δ : Ex n, α.degree = d → β.degree = d → γ.degree = d → δ.degree = d →
      α + β = γ + δ → monomial (Finsupp.single i0 (d*(d-1))) (1:k) * G.s (j+2) (y α * y β - y γ * y δ) =
        monomial α 1 * G.s (j+d) (z β) + monomial β 1 * G.s (j+d) (z α)
         - (monomial γ 1 * G.s (j+d) (z δ) + monomial δ 1 * G.s (j+d) (z γ)) := by
    intro α β γ δ h1 h2 h3 h4 hab
    have hr := hy.2 α β γ δ h1 h2 h3 h4 hab
    have hp := G.powF (hy.1 b hb).1 (2*(d-1))
    rw [mul_one, (hy.1 b hb).2] at hp
    have e : (y α * y β - y γ * y δ) * y b ^ (2*(d-1)) =
        (U d i0 y α * z β + U d i0 y β * z α - (U d i0 y γ * z δ + U d i0 y δ * z γ))
         + (z α * z β - z γ * z δ) := by
      have := congrArg (U d i0 y) hab
      rw [U_add, U_add] at this
      simp only [z]
      rw [two_mul, pow_add]
      linear_combination this
    have m1 : ∀ α β : Ex n, α.degree = d → β.degree = d → U d i0 y α * z β ∈ G.F (d+(j+d)) :=
      fun α β h1 h2 => G.mulF (hU α h1).1 (hz β h2)
    have m2 : ∀ α β : Ex n, α.degree = d → β.degree = d → z α * z β ∈ G.F (d+(j+d)+1) :=
      fun α β h1 h2 => G.mem_le (G.mulF (hz α h1) (hz β h2)) (by omega)
    have s1 : ∀ α β : Ex n, α.degree = d → β.degree = d → G.s (d+(j+d)) (U d i0 y α * z β) =
        monomial α 1 * monomial (Finsupp.single i0 (d*(d-1))) 1 * G.s (j+d) (z β) := by
      intro α β h1 h2
      rw [G.smul (hU α h1).1 (hz β h2), (hU α h1).2]
    have hL := G.smul hr hp.1
    rw [show j+2+2*(d-1) = d+(j+d) by omega, e, hp.2] at hL
    have m3 := sub_mem (m2 _ _ h1 h2) (m2 _ _ h3 h4)
    rw [G.sadd (sub_mem (add_mem (m1 _ _ h1 h2) (m1 _ _ h2 h1)) (add_mem (m1 _ _ h3 h4) (m1 _ _ h4 h3)))
      (G.mem_le m3 (by omega)), (G.szero (G.mem_le m3 (by omega))).2 m3,
      G.ssub (add_mem (m1 _ _ h1 h2) (m1 _ _ h2 h1)) (add_mem (m1 _ _ h3 h4) (m1 _ _ h4 h3)),
      G.sadd (m1 _ _ h1 h2) (m1 _ _ h2 h1), G.sadd (m1 _ _ h3 h4) (m1 _ _ h4 h3),
      s1 _ _ h1 h2, s1 _ _ h2 h1, s1 _ _ h3 h4, s1 _ _ h4 h3, monomial_pow, one_pow] at hL
    have hw : (monomial ((2*(d-1)) • b) (1:k)) = monomial (Finsupp.single i0 (d*(d-1))) 1 *
        monomial (Finsupp.single i0 (d*(d-1))) 1 := by
      rw [monomial_mul, one_mul, ← Finsupp.single_add]
      congr 1
      simp only [b, Finsupp.smul_single, smul_eq_mul]
      congr 1; ring_nf
    rw [hw] at hL
    have h0 : (monomial (Finsupp.single i0 (d*(d-1))) (1:k) : MvPolynomial (Fin n) k) ≠ 0 := by simp
    apply mul_left_cancel₀ h0
    linear_combination - hL
  obtain ⟨c, hc1, hc2⟩ := poly_corr hd i0 j (fun α => G.s (j+d) (z α)) (fun α h => G.shom (hz α h))
    (fun α β γ δ h1 h2 h3 h4 hab => ⟨_, key α β γ δ h1 h2 h3 h4 hab⟩)
  have : ∀ α, ∃ a, α.degree = d → a ∈ G.F (j+1) ∧ G.s (j+1) a = c α := by
    intro α
    by_cases h : α.degree = d
    · obtain ⟨a, h1, h2⟩ := G.ssurj (hc1 α h); exact ⟨a, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose l hl using this
  have hl2 : ∀ α, α.degree = d → l α ∈ G.F 2 := fun α h => G.mem_le (hl α h).1 (by omega)
  have hl1 : ∀ α, α.degree = d → l α ∈ G.F 1 := fun α h => G.mem_le (hl α h).1 (by omega)
  refine ⟨fun α => y α - l α, ⟨?_, ?_⟩, ?_⟩
  · intro α h
    refine ⟨sub_mem (hy.1 α h).1 (hl1 α h), ?_⟩
    rw [G.ssub (hy.1 α h).1 (hl1 α h), (hy.1 α h).2, (G.szero (hl1 α h)).2 (hl2 α h), sub_zero]
  · intro α β γ δ h1 h2 h3 h4 hab
    have hr := hy.2 α β γ δ h1 h2 h3 h4 hab
    have m1 : ∀ α β : Ex n, α.degree = d → β.degree = d → y α * l β ∈ G.F (j+2) := fun α β h1 h2 =>
      G.mem_le (G.mulF (hy.1 α h1).1 (hl β h2).1) (by omega)
    have m2 : ∀ α β : Ex n, α.degree = d → β.degree = d → l α * l β ∈ G.F (j+2+1) := fun α β h1 h2 =>
      G.mem_le (G.mulF (hl α h1).1 (hl β h2).1) (by omega)
    have s1 : ∀ α β : Ex n, α.degree = d → β.degree = d → G.s (j+2) (y α * l β) = monomial α 1 * c β := by
      intro α β h1 h2
      have := G.smul (hy.1 α h1).1 (hl β h2).1
      rw [show 1 + (j+1) = j+2 by omega] at this
      rw [this, (hy.1 α h1).2, (hl β h2).2]
    have e : (y α - l α) * (y β - l β) - (y γ - l γ) * (y δ - l δ) =
      ((y α * y β - y γ * y δ) - ((y α * l β + y β * l α) - (y γ * l δ + y δ * l γ)))
        + (l α * l β - l γ * l δ) := by ring
    rw [show j+1+2 = j+2+1 by omega]
    show (y α - l α) * (y β - l β) - (y γ - l γ) * (y δ - l δ) ∈ _
    rw [e]
    refine add_mem ?_ (sub_mem (m2 _ _ h1 h2) (m2 _ _ h3 h4))
    have m3 := add_mem (m1 _ _ h1 h2) (m1 _ _ h2 h1)
    have m4 := add_mem (m1 _ _ h3 h4) (m1 _ _ h4 h3)
    refine (G.szero (sub_mem hr (sub_mem m3 m4))).1 ?_
    rw [G.ssub hr (sub_mem m3 m4), G.ssub m3 m4, G.sadd (m1 _ _ h1 h2) (m1 _ _ h2 h1),
      G.sadd (m1 _ _ h3 h4) (m1 _ _ h4 h3), s1 _ _ h1 h2, s1 _ _ h2 h1, s1 _ _ h3 h4, s1 _ _ h4 h3]
    have h0 : (monomial (Finsupp.single i0 (d*(d-1))) (1:k) : MvPolynomial (Fin n) k) ≠ 0 := by simp
    apply mul_left_cancel₀ h0
    have := hc2 α β γ δ h1 h2 h3 h4 hab
    have k2 := key α β γ δ h1 h2 h3 h4 hab
    rw [mul_zero, mul_sub]
    linear_combination k2 - this
  · intro α h
    have : y α - l α - y α = - l α := by ring
    show y α - l α - y α ∈ _
    rw [this]; exact neg_mem (hl α h).1

end GrData
end OMA.Aux275215
namespace OMA.Aux275215

noncomputable def vero (n d : ℕ) (k : Type u) [CommRing k] :
    Subalgebra k (MvPolynomial (Fin n) k) :=
  Algebra.adjoin k { p : MvPolynomial (Fin n) k | p.IsHomogeneous d }

lemma exists_le_degree {n : ℕ} (ν : Ex n) (t : ℕ) (h : t ≤ ν.degree) : ∃ α ≤ ν, α.degree = t := by
  induction t with
  | zero => exact ⟨0, zero_le, by simp⟩
  | succ t ih =>
    obtain ⟨α, h1, h2⟩ := ih (by omega)
    have : ∃ i, α i < ν i := by
      by_contra hc
      push Not at hc
      have : ν ≤ α := fun i => hc i
      have := le_antisymm h1 this
      subst this; omega
    obtain ⟨i, hi⟩ := this
    refine ⟨α + Finsupp.single i 1, ?_, by simp [h2]⟩
    intro m
    by_cases hm : m = i
    · subst hm; simp; omega
    · simp [Finsupp.single_eq_of_ne hm]; exact h1 m

namespace GrData
variable {k : Type u} [Field k] {n d : ℕ} {A : Type u} [CommRing A] (G : GrData k n d A)

lemma exists_good_one : ∃ y, G.Good 1 y := by
  have : ∀ α : Ex n, ∃ a, α.degree = d → a ∈ G.F 1 ∧ G.s 1 a = monomial α 1 := by
    intro α
    by_cases h : α.degree = d
    · obtain ⟨a, h1, h2⟩ := G.ssurj (j := 1) (f := monomial α 1) (isHomogeneous_monomial _ (by omega))
      exact ⟨a, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose y hy using this
  refine ⟨y, hy, ?_⟩
  intro α β γ δ h1 h2 h3 h4 hab
  have m : ∀ α β : Ex n, α.degree = d → β.degree = d → y α * y β ∈ G.F (1+1) ∧
      G.s (1+1) (y α * y β) = monomial (α+β) 1 := by
    intro α β h1 h2
    refine ⟨G.mulF (hy α h1).1 (hy β h2).1, ?_⟩
    rw [G.smul (hy α h1).1 (hy β h2).1, (hy α h1).2, (hy β h2).2, monomial_mul, one_mul]
  refine (G.szero (sub_mem (m _ _ h1 h2).1 (m _ _ h3 h4).1)).1 ?_
  rw [G.ssub (m _ _ h1 h2).1 (m _ _ h3 h4).1, (m _ _ h1 h2).2, (m _ _ h3 h4).2, hab, sub_self]

lemma exists_exact (hd : 0 < d) (i0 : Fin n) : ∃ y : Ex n → A,
    (∀ α, α.degree = d → y α ∈ G.F 1 ∧ G.s 1 (y α) = monomial α 1) ∧
    ∀ α β γ δ, α.degree = d → β.degree = d → γ.degree = d → δ.degree = d →
      α + β = γ + δ → y α * y β = y γ * y δ := by
  have hstep : ∀ t (y : {y // G.Good (t+1) y}), ∃ y' : {y // G.Good (t+1+1) y},
      ∀ α, α.degree = d → y'.1 α - y.1 α ∈ G.F (t+1+1) := by
    rintro t ⟨y, hy⟩
    obtain ⟨y', h1, h2⟩ := G.step hd i0 (Nat.succ_pos t) hy
    exact ⟨⟨y', h1⟩, h2⟩
  choose nx hnx using hstep
  obtain ⟨y0, hy0⟩ := G.exists_good_one
  let f : (t : ℕ) → {y // G.Good (t+1) y} := fun t => Nat.rec ⟨y0, hy0⟩ (fun t y => nx t y) t
  have hf : ∀ t α, α.degree = d → (f (t+1)).1 α - (f t).1 α ∈ G.F (t+1+1) := fun t => hnx t (f t)
  have : ∀ α : Ex n, ∃ L, α.degree = d → ∀ t, L - (f t).1 α ∈ G.F t := by
    intro α
    by_cases h : α.degree = d
    · obtain ⟨L, hL⟩ := G.compl (fun t => (f t).1 α) fun t => G.mem_le (hf t α h) (by omega)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose L hL using this
  refine ⟨L, ?_, ?_⟩
  · intro α h
    have h1 := (f 2).2.1 α h
    have h2 := hL α h 2
    have h3 := G.mem_le h2 (show 1 ≤ 2 by omega)
    have e : L α = (f 2).1 α + (L α - (f 2).1 α) := by ring
    rw [e]
    refine ⟨add_mem h1.1 h3, ?_⟩
    rw [G.sadd h1.1 h3, (G.szero h3).2 h2, add_zero, h1.2]
  · intro α β γ δ h1 h2 h3 h4 hab
    rw [← sub_eq_zero]
    refine G.sep _ fun t => ?_
    have hr := G.mem_le ((f t).2.2 α β γ δ h1 h2 h3 h4 hab) (show t ≤ t+1+2 by omega)
    have e : L α * L β - L γ * L δ = ((f t).1 α * (f t).1 β - (f t).1 γ * (f t).1 δ)
      + ((L α - (f t).1 α) * L β + (f t).1 α * (L β - (f t).1 β)
        - ((L γ - (f t).1 γ) * L δ + (f t).1 γ * (L δ - (f t).1 δ))) := by ring
    rw [e]
    exact add_mem hr (sub_mem (add_mem (Ideal.mul_mem_right _ _ (hL α h1 t)) (Ideal.mul_mem_left _ _ (hL β h2 t)))
      (add_mem (Ideal.mul_mem_right _ _ (hL γ h3 t)) (Ideal.mul_mem_left _ _ (hL δ h4 t))))

lemma exists_hom_pos (hd : 0 < d) (i0 : Fin n) : ∃ φ : vero n d k →+* A,
    ∀ (j : ℕ) (f : vero n d k), (f : MvPolynomial (Fin n) k).IsHomogeneous (j*d) →
      φ f ∈ G.F j ∧ G.s j (φ f) = f := by
  obtain ⟨y, hy1, hy2⟩ := G.exists_exact hd i0
  have hgood : ∀ j, G.Good j y := fun j => ⟨hy1, fun α β γ δ h1 h2 h3 h4 hab => by
    rw [hy2 α β γ δ h1 h2 h3 h4 hab, sub_self]; exact zero_mem _⟩
  have := G.isDomain
  let K := FractionRing A
  let L := AlgebraicClosure K
  let ι : A →+* L := (algebraMap K L).comp (algebraMap A K)
  have hι : Function.Injective ι :=
    (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  set b : Ex n := Finsupp.single i0 d with hb
  have hbd : b.degree = d := Finsupp.degree_single _ _
  have hyb : y b ≠ 0 := by
    intro h
    have := (hy1 b hbd).2
    rw [h, G.s0] at this
    exact one_ne_zero (monomial_eq_zero.1 this.symm)
  have hιb : ι (y b) ≠ 0 := by rw [Ne, map_eq_zero_iff ι hι]; exact hyb
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (ι (y b)) hd
  have hzz : ∀ α : Ex n, α.degree = d → y α * y b ^ (d-1) = U d i0 y α := by
    intro α h
    rw [← sub_eq_zero]
    exact G.sep _ fun i => G.mem_le (G.zmem hd i0 (hgood i) α h) (by omega)
  let Φ : MvPolynomial (Fin n) k →+* L :=
    eval₂Hom (ι.comp G.κ) (fun m => ι (y (um d i0 m)) / ι (y b) * τ)
  have hΦC : ∀ c, Φ (C c) = ι (G.κ c) := fun c => by simp [Φ]
  have hΦ : ∀ α : Ex n, α.degree = d → Φ (monomial α 1) = ι (y α) := by
    intro α h
    have h1 : Φ (monomial α 1) = ∏ m, (ι (y (um d i0 m)) / ι (y b) * τ) ^ α m := by
      simp only [Φ, coe_eval₂Hom, eval₂_monomial, map_one, one_mul]
      exact Finsupp.prod_fintype _ _ (by simp)
    have h2 : ∑ m, α m = d := by rw [← h, Finsupp.degree_eq_sum]
    rw [h1]
    simp only [mul_pow, div_pow, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, h2]
    have h3 := congrArg ι (hzz α h)
    simp only [U, map_mul, map_pow, map_prod] at h3
    rw [hτ, ← h3, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hιb), mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  have hmon : ∀ (j : ℕ) (ν : Ex n), ν.degree = j*d → ∃ a ∈ G.F j, G.s j a = monomial ν 1 ∧ ι a = Φ (monomial ν 1) := by
    intro j
    induction j with
    | zero =>
      intro ν h
      rw [zero_mul, Finsupp.degree_eq_zero_iff] at h
      subst h
      have : (monomial (0 : Ex n) (1:k)) = 1 := rfl
      exact ⟨1, G.mem0 _, by rw [G.s1, this], by rw [this, map_one, map_one]⟩
    | succ j ih =>
      intro ν h
      rw [add_mul, one_mul] at h
      obtain ⟨α, h1, h2⟩ := exists_le_degree ν d (by omega)
      obtain ⟨γ, rfl⟩ := exists_add_of_le h1
      rw [map_add, h2] at h
      obtain ⟨a, ha1, ha2, ha3⟩ := ih γ (by omega)
      have hm : (monomial (α+γ) (1:k)) = monomial γ 1 * monomial α 1 := by
        rw [monomial_mul, one_mul, add_comm]
      refine ⟨a * y α, G.mulF ha1 (hy1 α h2).1, ?_, ?_⟩
      · rw [G.smul ha1 (hy1 α h2).1, ha2, (hy1 α h2).2, hm]
      · rw [map_mul, ha3, hm, map_mul, hΦ α h2]
  have hhom : ∀ (j : ℕ) (f : MvPolynomial (Fin n) k), f.IsHomogeneous (j*d) →
      ∃ a ∈ G.F j, G.s j a = f ∧ ι a = Φ f := by
    intro j f hf
    rw [f.as_sum]
    refine Finset.sum_induction _ (fun f => ∃ a ∈ G.F j, G.s j a = f ∧ ι a = Φ f) ?_ ?_ ?_
    · rintro f g ⟨a, h1, h2, h3⟩ ⟨a', h1', h2', h3'⟩
      exact ⟨a + a', add_mem h1 h1', by rw [G.sadd h1 h1', h2, h2'], by rw [map_add, map_add, h3, h3']⟩
    · exact ⟨0, zero_mem _, G.s0 j, by simp⟩
    · intro ν hν
      obtain ⟨a, h1, h2, h3⟩ := hmon j ν (by
        by_contra hc
        exact (mem_support_iff.1 hν) (hf.coeff_eq_zero hc))
      have hm : (monomial ν (coeff ν f)) = C (coeff ν f) * monomial ν 1 := by rw [C_mul_monomial, mul_one]
      refine ⟨G.κ (coeff ν f) * a, Ideal.mul_mem_left _ _ h1, ?_, ?_⟩
      · have := G.smul (G.mem0 (G.κ (coeff ν f))) h1
        rw [zero_add] at this
        rw [this, G.sC, h2, hm]
      · rw [map_mul, h3, hm, map_mul, hΦC]
  have hS : ∀ f ∈ vero n d k, Φ f ∈ ι.range := by
    intro f hf
    refine Algebra.adjoin_induction (p := fun f _ => Φ f ∈ ι.range) ?_ ?_ ?_ ?_ hf
    · intro f hf
      obtain ⟨a, _, _, h⟩ := hhom 1 f (by rw [one_mul]; exact hf)
      exact ⟨a, h⟩
    · intro c; exact ⟨G.κ c, (hΦC c).symm⟩
    · intro f g _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro f g _ _ h1 h2; rw [map_mul]; exact mul_mem h1 h2
  let E : A ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  let ψ : vero n d k →+* ι.range := (Φ.comp (vero n d k).val.toRingHom).codRestrict ι.range (fun f => hS f.1 f.2)
  let φ : vero n d k →+* A := E.symm.toRingHom.comp ψ
  have hφ : ∀ f, ι (φ f) = Φ f := by
    intro f
    have : E (φ f) = ψ f := E.apply_symm_apply _
    exact congrArg Subtype.val this
  refine ⟨φ, fun j f hf => ?_⟩
  obtain ⟨a, h1, h2, h3⟩ := hhom j f hf
  have : φ f = a := hι (by rw [hφ, h3])
  rw [this]; exact ⟨h1, h2⟩

lemma exists_hom (hd : 0 < d) : ∃ φ : vero n d k →+* A,
    ∀ (j : ℕ) (f : vero n d k), (f : MvPolynomial (Fin n) k).IsHomogeneous (j*d) →
      φ f ∈ G.F j ∧ G.s j (φ f) = f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨(eval₂Hom G.κ (fun i => i.elim0)).comp (vero 0 d k).val.toRingHom, ?_⟩
    intro j f hf
    obtain ⟨f, hf'⟩ := f
    obtain ⟨c, rfl⟩ := C_surjective (Fin 0) f
    simp only [RingHom.comp_apply]
    have hh : (eval₂Hom G.κ (fun i : Fin 0 => i.elim0)) ((vero 0 d k).val.toRingHom ⟨C c, hf'⟩) = G.κ c := by
      show (eval₂Hom G.κ (fun i : Fin 0 => i.elim0)) (C c) = _
      simp
    rw [hh]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨G.mem0 _, G.sC c⟩
    · have hc : c = 0 := by
        by_contra hc
        have := hf.inj_right (isHomogeneous_C _ c) (by simpa using hc)
        have := Nat.mul_pos hj hd
        omega
      subst hc
      simp [G.s0]
  · exact G.exists_hom_pos hd ⟨0, hn⟩

end GrData
end OMA.Aux275215
namespace OMA.Aux275215

lemma split_pow {S : Type u} [CommRing S] (J : Ideal S) (H : ℕ → AddSubmonoid S)
    (hmul : ∀ i j a b, a ∈ H i → b ∈ H j → a*b ∈ H (i+j))
    (hJ : J = Ideal.span (H 1 : Set S)) (h0 : ∀ x, ∃ h ∈ H 0, x - h ∈ J) :
    ∀ j x, x ∈ J^j → ∃ h ∈ H j, x - h ∈ J^(j+1) := by
  have h1 : ∀ x ∈ J, ∃ h ∈ H 1, x - h ∈ J^2 := by
    intro x hx
    rw [hJ] at hx
    refine Submodule.span_induction (p := fun x _ => ∃ h ∈ H 1, x - h ∈ J^2) ?_ ?_ ?_ ?_ hx
    · intro x hx; exact ⟨x, hx, by rw [sub_self]; exact zero_mem _⟩
    · exact ⟨0, zero_mem _, by rw [sub_self]; exact zero_mem _⟩
    · rintro x y _ _ ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
      exact ⟨h+h', add_mem h1 h1', by rw [add_sub_add_comm]; exact add_mem h2 h2'⟩
    · rintro a x hx ⟨h, h1, h2⟩
      replace hx : x ∈ J := by rw [hJ]; exact hx
      obtain ⟨g, hg1, hg2⟩ := h0 a
      refine ⟨g*h, by simpa using hmul 0 1 g h hg1 h1, ?_⟩
      have : a • x - g * h = (a - g) * x + g * (x - h) := by rw [smul_eq_mul]; ring
      rw [this]
      refine add_mem ?_ (Ideal.mul_mem_left _ _ h2)
      rw [pow_two]; exact Ideal.mul_mem_mul hg2 hx
  intro j
  induction j with
  | zero => intro x _; simpa using h0 x
  | succ j ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨g, hg1, hg2⟩ := ih a ha
      obtain ⟨h, hh1, hh2⟩ := h1 b hb
      refine ⟨g*h, hmul _ _ _ _ hg1 hh1, ?_⟩
      have hgJ : g ∈ J^j := by
        have := sub_mem ha (Ideal.pow_le_pow_right (Nat.le_succ j) hg2)
        simpa using this
      have : a * b - g * h = (a - g) * b + g * (b - h) := by ring
      rw [this]
      refine add_mem ?_ ?_
      · rw [pow_succ]; exact Ideal.mul_mem_mul hg2 hb
      · rw [show j+1+1 = j+2 by rfl, pow_add]; exact Ideal.mul_mem_mul hgJ hh2
    · rintro x y ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
      exact ⟨h+h', add_mem h1 h1', by rw [add_sub_add_comm]; exact add_mem h2 h2'⟩

section V
variable {k : Type u} [Field k] {n d : ℕ}

/-- homogeneous elements of degree `j*d` -/
def vH (n d : ℕ) (k : Type u) [Field k] (j : ℕ) : AddSubmonoid (vero n d k) where
  carrier := {f | (f : MvPolynomial (Fin n) k).IsHomogeneous (j*d)}
  zero_mem' := isHomogeneous_zero _ _ _
  add_mem' := fun h1 h2 => IsHomogeneous.add h1 h2

noncomputable def vJ (n d : ℕ) (k : Type u) [Field k] : Ideal (vero n d k) := Ideal.span (vH n d k 1 : Set (vero n d k))

lemma vC_mem (c : k) : C c ∈ vero n d k := (vero n d k).algebraMap_mem c

lemma vsub (f : vero n d k) : f - ⟨C (constantCoeff (f : MvPolynomial (Fin n) k)), vC_mem _⟩ ∈ vJ n d k := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have : vJ n d k = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      apply Ideal.subset_span
      show IsHomogeneous _ _
      rw [hd]; exact isHomogeneous_one _ _
    rw [this]; trivial
  obtain ⟨f, hf⟩ := f
  refine Algebra.adjoin_induction (p := fun f hf => (⟨f, hf⟩ : vero n d k) -
    ⟨C (constantCoeff f), vC_mem _⟩ ∈ vJ n d k) ?_ ?_ ?_ ?_ hf
  · intro f hf
    have h0 : constantCoeff f = 0 := by
      rw [constantCoeff_eq]
      exact IsHomogeneous.coeff_eq_zero hf (by simp; omega)
    simp only [h0, map_zero]
    have : (⟨0, (by simpa using vC_mem (0:k))⟩ : vero n d k) = 0 := rfl
    rw [this, sub_zero]
    apply Ideal.subset_span
    show IsHomogeneous _ _
    rw [one_mul]; exact hf
  · intro c
    have : (⟨algebraMap k _ c, (vero n d k).algebraMap_mem c⟩ : vero n d k) -
      ⟨C (constantCoeff (algebraMap k (MvPolynomial (Fin n) k) c)), vC_mem _⟩ = 0 := by
      rw [sub_eq_zero]; apply Subtype.ext
      simp [algebraMap_eq]
    rw [this]; exact zero_mem _
  · intro f g hf hg h1 h2
    have := add_mem h1 h2
    convert this using 1
    apply Subtype.ext; simp; ring
  · intro f g hf hg h1 h2
    have := add_mem (Ideal.mul_mem_right ⟨g, hg⟩ _ h1)
      (Ideal.mul_mem_left _ (⟨C (constantCoeff f), vC_mem _⟩ : vero n d k) h2)
    convert this using 1
    apply Subtype.ext; simp; ring

lemma vsplit (j : ℕ) (x : vero n d k) (hx : x ∈ vJ n d k ^ j) :
    ∃ h ∈ vH n d k j, x - h ∈ vJ n d k ^ (j+1) := by
  refine split_pow (vJ n d k) (vH n d k) ?_ rfl ?_ j x hx
  · intro i j a b ha hb
    show IsHomogeneous _ _
    rw [add_mul]; exact IsHomogeneous.mul ha hb
  · intro x
    refine ⟨_, ?_, vsub x⟩
    show IsHomogeneous _ _
    rw [zero_mul]; exact isHomogeneous_C _ _

def Lo (d N : ℕ) (f : MvPolynomial (Fin n) k) : Prop := ∀ ν : Ex n, ν.degree < N*d → coeff ν f = 0

lemma Lo_mul {M N : ℕ} {f g : MvPolynomial (Fin n) k} (hf : Lo d M f) (hg : Lo d N g) :
    Lo d (M+N) (f*g) := by
  classical
  intro ν hν
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have := congrArg Finsupp.degree hp
  rw [map_add] at this
  rw [add_mul] at hν
  by_cases h : p.1.degree < M*d
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma vJ_Lo (N : ℕ) (x : vero n d k) (hx : x ∈ vJ n d k ^ N) : Lo d N (x : MvPolynomial (Fin n) k) := by
  have h0 : ∀ f : MvPolynomial (Fin n) k, Lo d 0 f := fun f ν h => by simp at h
  induction N generalizing x with
  | zero => exact h0 _
  | succ N ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      refine Lo_mul (ih a ha) ?_
      refine Submodule.span_induction (p := fun (x : vero n d k) _ => Lo d 1 (x : MvPolynomial (Fin n) k)) ?_ ?_ ?_ ?_ hb
      · intro x hx ν hν
        exact IsHomogeneous.coeff_eq_zero hx hν.ne
      · intro ν _; simp
      · intro x y _ _ h1 h2 ν hν
        simp [h1 ν hν, h2 ν hν]
      · intro a x _ h1
        have := Lo_mul (h0 (a : MvPolynomial (Fin n) k)) h1
        rw [zero_add] at this
        exact this
    · intro x y h1 h2 ν hν
      simp [h1 ν hν, h2 ν hν]

def HM (n d : ℕ) (k : Type u) [Field k] (j : ℕ) (f : MvPolynomial (Fin n) k) : Prop :=
    ∃ x : vero n d k, (x : MvPolynomial (Fin n) k) = f ∧ x ∈ vJ n d k ^ j

lemma pow_mul_mem' {S : Type u} [CommRing S] (J : Ideal S) {i j : ℕ} {x y : S} (hx : x ∈ J^i) (hy : y ∈ J^j) :
    x*y ∈ J^(i+j) := by
  rw [pow_add]; exact Ideal.mul_mem_mul hx hy

lemma HM_mul {i j : ℕ} {f g : MvPolynomial (Fin n) k} (hf : HM n d k i f) (hg : HM n d k j g) :
    HM n d k (i+j) (f*g) := by
  obtain ⟨x, rfl, h2⟩ := hf
  obtain ⟨y, rfl, h4⟩ := hg
  exact ⟨x*y, rfl, pow_mul_mem' _ h2 h4⟩

lemma HM_add {j : ℕ} {f g : MvPolynomial (Fin n) k} (hf : HM n d k j f) (hg : HM n d k j g) :
    HM n d k j (f+g) := by
  obtain ⟨x, rfl, h2⟩ := hf
  obtain ⟨y, rfl, h4⟩ := hg
  exact ⟨x+y, rfl, add_mem h2 h4⟩

lemma HM_one {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous d) : HM n d k 1 f := by
  refine ⟨⟨f, Algebra.subset_adjoin hf⟩, rfl, ?_⟩
  rw [pow_one]
  apply Ideal.subset_span
  show IsHomogeneous _ _
  rw [one_mul]; exact hf

lemma HM_C (c : k) : HM n d k 0 (C c) := ⟨⟨C c, vC_mem c⟩, rfl, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩

lemma hom_mem (j : ℕ) (f : MvPolynomial (Fin n) k) (hf : f.IsHomogeneous (j*d)) : HM n d k j f := by
  have hm : ∀ (j : ℕ) (ν : Ex n) (c : k), ν.degree = j*d → HM n d k j (monomial ν c) := by
    intro j
    induction j with
    | zero =>
      intro ν c h
      rw [zero_mul, Finsupp.degree_eq_zero_iff] at h
      subst h
      exact HM_C c
    | succ j ih =>
      intro ν c h
      rw [add_mul, one_mul] at h
      obtain ⟨α, h1, h2⟩ := exists_le_degree ν d (by omega)
      obtain ⟨γ, rfl⟩ := exists_add_of_le h1
      rw [map_add, h2] at h
      have h5 : (monomial α (1:k)).IsHomogeneous d := isHomogeneous_monomial _ h2
      have hm : (monomial (α+γ) c) = monomial γ c * monomial α (1:k) := by
        rw [monomial_mul, mul_one, add_comm]
      rw [hm]
      exact HM_mul (ih γ c (by omega)) (HM_one h5)
  rw [f.as_sum]
  refine Finset.sum_induction _ (fun f => HM n d k j f) (fun f g => HM_add) ?_ ?_
  · exact ⟨0, rfl, zero_mem _⟩
  · intro ν hν
    refine hm j ν _ ?_
    by_contra hc
    exact (mem_support_iff.1 hν) (hf.coeff_eq_zero hc)

lemma vH_mem {j : ℕ} {x : vero n d k} (hx : x ∈ vH n d k j) : x ∈ vJ n d k ^ j :=
  by
  obtain ⟨y, h1, h⟩ := hom_mem j _ hx
  rw [← Subtype.ext h1]; exact h

/-- leading form -/
noncomputable def lead (d j : ℕ) (x : vero n d k) : MvPolynomial (Fin n) k :=
  homogeneousComponent (j*d) (x : MvPolynomial (Fin n) k)

lemma lead_add (j : ℕ) (x y : vero n d k) : lead d j (x+y) = lead d j x + lead d j y := by
  rw [lead, lead, lead, ← map_add]; rfl

lemma lead_zero_of (hd : 0 < d) {j : ℕ} {x : vero n d k} (hx : x ∈ vJ n d k ^ (j+1)) : lead d j x = 0 := by
  ext ν
  rw [lead, coeff_homogeneousComponent]
  split_ifs with h
  · rw [vJ_Lo _ _ hx ν (by rw [h]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) hd)]; simp
  · simp

lemma lead_eq (hd : 0 < d) {j : ℕ} {x h : vero n d k} (hh : h ∈ vH n d k j) (hx : x - h ∈ vJ n d k ^ (j+1)) :
    lead d j x = h := by
  have h1 := lead_zero_of hd hx
  simp only [lead, AddSubgroupClass.coe_sub, map_sub] at h1
  rw [lead, sub_eq_zero.1 h1]
  exact homogeneousComponent_eq_self hh

lemma lead_mul (hd : 0 < d) {i j : ℕ} {x y : vero n d k} (hx : x ∈ vJ n d k ^ i) (hy : y ∈ vJ n d k ^ j) :
    lead d (i+j) (x*y) = lead d i x * lead d j y := by
  obtain ⟨g, hg1, hg2⟩ := vsplit i x hx
  obtain ⟨h, hh1, hh2⟩ := vsplit j y hy
  rw [lead_eq hd hg1 hg2, lead_eq hd hh1 hh2]
  have hm : g * h ∈ vH n d k (i+j) := by
    show IsHomogeneous _ _
    rw [add_mul]; exact IsHomogeneous.mul hg1 hh1
  rw [lead_eq hd hm]
  · rfl
  · have : x * y - g * h = (x - g) * y + g * (y - h) := by ring
    rw [this]
    refine add_mem ?_ ?_
    · rw [show i + j + 1 = (i+1) + j by omega, pow_add]; exact Ideal.mul_mem_mul hg2 hy
    · rw [show i + j + 1 = i + (j+1) by omega, pow_add]; exact Ideal.mul_mem_mul (vH_mem hg1) hh2

lemma lead_eq_zero_iff (hd : 0 < d) {j : ℕ} {x : vero n d k} (hx : x ∈ vJ n d k ^ j) :
    lead d j x = 0 ↔ x ∈ vJ n d k ^ (j+1) := by
  refine ⟨fun h => ?_, lead_zero_of hd⟩
  obtain ⟨g, hg1, hg2⟩ := vsplit j x hx
  rw [lead_eq hd hg1 hg2] at h
  have : g = 0 := Subtype.ext h
  rw [this, sub_zero] at hg2
  exact hg2


lemma evalA_succ {R : Type u} [CommRing R] (I : Ideal R) (N : ℕ) (x : AdicCompletion I R) (f : R)
    (h : Ideal.Quotient.mk (I^(N+1)) f = AdicCompletion.evalₐ I (N+1) x) :
    Ideal.Quotient.mk (I^N) f = AdicCompletion.evalₐ I N x := by
  obtain ⟨r, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk] at h ⊢
  rw [← AdicCompletion.Ideal.mk_eq_mk I (Nat.le_succ N) r]
  rw [Ideal.Quotient.eq] at h ⊢
  exact Ideal.pow_le_pow_right (Nat.le_succ N) h

lemma assemble {S A : Type u} [CommRing S] [CommRing A] (J : Ideal S) (F : ℕ → Ideal A) (φ : S →+* A)
    (hF : ∀ {i j : ℕ} {a : A}, i ≤ j → a ∈ F j → a ∈ F i)
    (sep : ∀ a, (∀ i, a ∈ F i) → a = 0)
    (compl : ∀ a : ℕ → A, (∀ i, a (i+1) - a i ∈ F i) → ∃ L, ∀ i, L - a i ∈ F i)
    (hJ : ∀ N x, x ∈ J ^ N → φ x ∈ F N) (hJ' : ∀ N x, φ x ∈ F N → x ∈ J ^ N)
    (happ : ∀ N a, ∃ x, a - φ x ∈ F N) : Nonempty (A ≃+* AdicCompletion J S) := by
  have hJc : ∀ N, J ^ N ≤ (F N).comap φ := fun N x hx => hJ N x hx
  let qm : (N : ℕ) → (S ⧸ J ^ N →+* A ⧸ F N) := fun N => Ideal.quotientMap (F N) φ (hJc N)
  have hqm : ∀ N x, qm N (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x) := fun N x => rfl
  have hbij : ∀ N, Function.Bijective (qm N) := by
    intro N
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hqm, Ideal.Quotient.eq_zero_iff_mem] at hq
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ' N x hq)
    · intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨x, hx⟩ := happ N a
      exact ⟨Ideal.Quotient.mk _ x, (Ideal.Quotient.eq.2 hx).symm⟩
  let g : (N : ℕ) → A →+* S ⧸ J ^ N := fun N =>
    (RingEquiv.ofBijective _ (hbij N)).symm.toRingHom.comp (Ideal.Quotient.mk (F N))
  have hg : ∀ N x, g N (φ x) = Ideal.Quotient.mk _ x := by
    intro N x
    show (RingEquiv.ofBijective _ (hbij N)).symm (Ideal.Quotient.mk (F N) (φ x)) = _
    rw [RingEquiv.symm_apply_eq]
    rfl
  have hg0 : ∀ N a, g N a = 0 ↔ a ∈ F N := by
    intro N a
    show (RingEquiv.ofBijective _ (hbij N)).symm (Ideal.Quotient.mk (F N) a) = 0 ↔ _
    rw [RingEquiv.symm_apply_eq, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hcompat : ∀ {m N : ℕ} (hle : m ≤ N), (Ideal.Quotient.factorPow (J) hle).comp (g N) = g m := by
    intro m N hle
    refine RingHom.ext fun a => ?_
    obtain ⟨x, hx⟩ := happ N a
    have e1 : ∀ m, m ≤ N → g m a = Ideal.Quotient.mk _ x := by
      intro m hm
      rw [← hg, ← sub_eq_zero, ← map_sub, hg0]
      exact hF hm hx
    show Ideal.Quotient.factorPow (J) hle (g N a) = g m a
    rw [e1 N le_rfl, e1 m hle]
    rfl
  let Θ := AdicCompletion.liftRingHom (J) g hcompat
  have hΘ : ∀ N a, AdicCompletion.evalₐ (J) N (Θ a) = g N a := fun N a =>
    AdicCompletion.evalₐ_liftRingHom _ g hcompat N a
  refine ⟨RingEquiv.ofBijective Θ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    refine sep a fun i => ?_
    rw [← hg0, ← hΘ, ha, map_zero]
  · intro x
    have : ∀ N, ∃ f : S, Ideal.Quotient.mk _ f = AdicCompletion.evalₐ (J) N x :=
      fun N => Ideal.Quotient.mk_surjective _
    choose f hf using this
    obtain ⟨L, hL⟩ := compl (fun N => φ (f N)) (by
      intro N
      rw [← map_sub]
      apply hJ
      rw [← Ideal.Quotient.eq, hf]
      exact evalA_succ _ _ _ _ (hf _))
    refine ⟨L, AdicCompletion.ext_evalₐ fun N => ?_⟩
    rw [hΘ, ← hf, ← hg, ← sub_eq_zero, ← map_sub, hg0]
    exact hL N

lemma final {A : Type u} [CommRing A] (G : GrData k n d A) (hd : 0 < d) : Nonempty (A ≃+* AdicCompletion (vJ n d k) (vero n d k)) := by
  obtain ⟨φ, hφ⟩ := G.exists_hom hd
  have hJ : ∀ N x, x ∈ vJ n d k ^ N → φ x ∈ G.F N := by
    have h1 : vJ n d k ≤ (G.F 1).comap φ := by
      refine Ideal.span_le.2 fun x hx => (hφ 1 x hx).1
    intro N
    induction N with
    | zero => intro x _; exact G.mem0 _
    | succ N ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb; rw [map_mul]; exact G.mulF (ih a ha) (h1 hb)
      · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  have hJ' : ∀ N x, φ x ∈ G.F N → x ∈ vJ n d k ^ N := by
    intro N
    induction N with
    | zero => intro x _; simp
    | succ N ih =>
      intro x hx
      obtain ⟨h, hh1, hh2⟩ := vsplit N x (ih x (G.mem_le hx (by omega)))
      have h3 := sub_mem hx (hJ _ _ hh2)
      rw [← map_sub, sub_sub_cancel] at h3
      have h4 := hφ N h hh1
      rw [(G.szero h4.1).2 h3] at h4
      have : h = 0 := Subtype.ext h4.2.symm
      rw [this, sub_zero] at hh2
      exact hh2
  have happ : ∀ N a, ∃ x, a - φ x ∈ G.F N := by
    intro N a
    induction N with
    | zero => exact ⟨0, G.mem0 _⟩
    | succ N ih =>
      obtain ⟨x, hx⟩ := ih
      have hh := G.shom hx
      obtain ⟨z, hz, _⟩ := hom_mem N _ hh
      refine ⟨x + z, ?_⟩
      have h4 := hφ N z (by rw [hz]; exact hh)
      rw [map_add, ← sub_sub]
      refine (G.szero (sub_mem hx h4.1)).1 ?_
      rw [G.ssub hx h4.1, h4.2, hz, sub_self]
  exact assemble (vJ n d k) G.F φ (fun h1 h2 => G.mem_le h2 h1) G.sep G.compl hJ hJ' happ

end V
end OMA.Aux275215
namespace OMA.Aux275215

structure RData (k : Type u) [Field k] (n d : ℕ) {R : Type u} [CommRing R] (I : Ideal R) where
  κ : k →+* R
  s : ℕ → R → MvPolynomial (Fin n) k
  sadd : ∀ {j : ℕ} {a b : R}, a ∈ I^j → b ∈ I^j → s j (a+b) = s j a + s j b
  smul : ∀ {i j : ℕ} {a b : R}, a ∈ I^i → b ∈ I^j → s (i+j) (a*b) = s i a * s j b
  szero : ∀ {j : ℕ} {a : R}, a ∈ I^j → (s j a = 0 ↔ a ∈ I^(j+1))
  shom : ∀ {j : ℕ} {a : R}, a ∈ I^j → (s j a).IsHomogeneous (j*d)
  ssurj : ∀ {j : ℕ} {f : MvPolynomial (Fin n) k}, f.IsHomogeneous (j*d) → ∃ a ∈ I^j, s j a = f
  sC : ∀ c, s 0 (κ c) = C c

section compl
variable {R : Type u} [CommRing R] (I : Ideal R)

/-- `r` represents `a` modulo `I^N` -/
def Rep (a : AdicCompletion I R) (N : ℕ) (r : R) : Prop :=
  a.val N = Ideal.Quotient.mk (I^N • ⊤ : Ideal R) r

lemma top_eq (N : ℕ) : (I^N • ⊤ : Ideal R) = I^N := by ext x; simp

lemma ex_rep (a : AdicCompletion I R) (N : ℕ) : ∃ r, Rep I a N r := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a.val N)
  exact ⟨r, hr.symm⟩

variable {I}
lemma Rep.mono {a : AdicCompletion I R} {M N : ℕ} {r : R} (h : Rep I a N r) (hMN : M ≤ N) : Rep I a M r := by
  have := a.2 hMN
  rw [Rep] at h ⊢
  have e := this.symm
  rw [h] at e
  exact e

lemma Rep.mul {a b : AdicCompletion I R} {N : ℕ} {r t : R} (h : Rep I a N r) (h' : Rep I b N t) :
    Rep I (a*b) N (r*t) := by
  rw [Rep, AdicCompletion.val_mul, h, h', map_mul]

lemma Rep.add {a b : AdicCompletion I R} {N : ℕ} {r t : R} (h : Rep I a N r) (h' : Rep I b N t) :
    Rep I (a+b) N (r+t) := by
  rw [Rep, AdicCompletion.val_add_apply, h, h', map_add]

lemma Rep.sub {a b : AdicCompletion I R} {N : ℕ} {r t : R} (h : Rep I a N r) (h' : Rep I b N t) :
    Rep I (a-b) N (r-t) := by
  rw [Rep, AdicCompletion.val_sub_apply, h, h', map_sub]

lemma Rep.congr {a : AdicCompletion I R} {N : ℕ} {r t : R} (h : Rep I a N r) (h' : Rep I a N t) :
    r - t ∈ I^N := by
  rw [Rep] at h h'
  rw [h, Ideal.Quotient.eq, top_eq] at h'
  exact h'

lemma Rep.zero_iff {a : AdicCompletion I R} {N : ℕ} {r : R} (h : Rep I a N r) :
    a.val N = 0 ↔ r ∈ I^N := by
  rw [h, Ideal.Quotient.eq_zero_iff_mem, top_eq]

lemma rep_alg (r : R) (N : ℕ) : Rep I (algebraMap R (AdicCompletion I R) r) N r := rfl

variable (I)
def Fh (i : ℕ) : Ideal (AdicCompletion I R) where
  carrier := {a | a.val i = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    show (a+b).val i = 0
    rw [AdicCompletion.val_add_apply, ha, hb, add_zero]
  smul_mem' := by
    intro c a ha
    show (c*a).val i = 0
    rw [AdicCompletion.val_mul, ha, mul_zero]

variable {I}
lemma mem_Fh {a : AdicCompletion I R} {N : ℕ} {r : R} (h : Rep I a N r) : a ∈ Fh I N ↔ r ∈ I^N :=
  h.zero_iff

lemma mem_Fh' {a : AdicCompletion I R} {M N : ℕ} {r : R} (h : Rep I a N r) (hM : M ≤ N) :
    a ∈ Fh I M ↔ r ∈ I^M := (h.mono hM).zero_iff

lemma Fh_compl (a : ℕ → AdicCompletion I R) (h : ∀ i, a (i+1) - a i ∈ Fh I i) :
    ∃ L, ∀ i, L - a i ∈ Fh I i := by
  have anti : ∀ i, Fh I (i+1) ≤ Fh I i := by
    intro i x hx
    obtain ⟨r, hr⟩ := ex_rep I x (i+1)
    rw [mem_Fh hr] at hx
    rw [mem_Fh' hr (Nat.le_succ i)]
    exact Ideal.pow_le_pow_right (Nat.le_succ i) hx
  have hanti : Antitone (Fh I) := antitone_nat_of_succ_le anti
  have h2 : ∀ m t, a (m+t) - a m ∈ Fh I m := by
    intro m t
    induction t with
    | zero => simp
    | succ t ih =>
      have e : a (m+(t+1)) - a m = (a (m+t+1) - a (m+t)) + (a (m+t) - a m) := by rw [add_assoc]; ring
      rw [e]
      exact add_mem (hanti (by omega) (h (m+t))) ih
  have hprop : ∀ {m N : ℕ} (hmN : m ≤ N), AdicCompletion.transitionMap I R hmN ((a N).val N) = (a m).val m := by
    intro m N hmN
    rw [(a N).2 hmN]
    obtain ⟨t, rfl⟩ := exists_add_of_le hmN
    have : (a (m+t) - a m).val m = 0 := h2 m t
    rw [AdicCompletion.val_sub_apply, sub_eq_zero] at this
    exact this
  let L : AdicCompletion I R := ⟨fun N => (a N).val N, hprop⟩
  refine ⟨L, fun i => ?_⟩
  show (L - a i).val i = 0
  rw [AdicCompletion.val_sub_apply]
  exact sub_self _

variable {k : Type u} [Field k] {n d : ℕ} (D : RData k n d I)

lemma s_congr {j : ℕ} {r t : R} (hr : r ∈ I^j) (h : r - t ∈ I^(j+1)) : D.s j r = D.s j t := by
  have h2 : r - t ∈ I^j := Ideal.pow_le_pow_right (Nat.le_succ j) h
  have ht : t ∈ I^j := by have := sub_mem hr h2; simpa using this
  have := D.sadd ht h2
  rw [(D.szero h2).2 h, add_zero, add_sub_cancel] at this
  exact this

noncomputable def sh (j : ℕ) (a : AdicCompletion I R) : MvPolynomial (Fin n) k := D.s j (ex_rep I a (j+1)).choose

lemma sh_eq {j : ℕ} {a : AdicCompletion I R} (ha : a ∈ Fh I j) {r : R} (hr : Rep I a (j+1) r) :
    sh D j a = D.s j r := by
  have h := (ex_rep I a (j+1)).choose_spec
  exact s_congr D ((mem_Fh' h (Nat.le_succ j)).1 ha) (h.congr hr)

noncomputable def toGr : GrData k n d (AdicCompletion I R) where
  κ := (algebraMap R (AdicCompletion I R)).comp D.κ
  F := Fh I
  s := sh D
  F0 := by
    rw [Ideal.eq_top_iff_one]
    exact (mem_Fh (I := I) (a := 1) (N := 0) (r := 1) rfl).2 (by simp)
  anti := by
    intro i x hx
    obtain ⟨r, hr⟩ := ex_rep I x (i+1)
    rw [mem_Fh hr] at hx
    rw [mem_Fh' hr (Nat.le_succ i)]
    exact Ideal.pow_le_pow_right (Nat.le_succ i) hx
  mulF := by
    intro i j a b ha hb
    obtain ⟨r, hr⟩ := ex_rep I a (i+j)
    obtain ⟨t, ht⟩ := ex_rep I b (i+j)
    rw [mem_Fh' hr (by omega)] at ha
    rw [mem_Fh' ht (by omega)] at hb
    rw [mem_Fh (hr.mul ht)]
    exact pow_mul_mem' _ ha hb
  sep := fun a h => AdicCompletion.ext fun i => h i
  compl := Fh_compl
  sadd := by
    intro j a b ha hb
    obtain ⟨r, hr⟩ := ex_rep I a (j+1)
    obtain ⟨t, ht⟩ := ex_rep I b (j+1)
    rw [sh_eq D ha hr, sh_eq D hb ht, sh_eq D (add_mem ha hb) (hr.add ht)]
    rw [mem_Fh' hr (by omega)] at ha
    rw [mem_Fh' ht (by omega)] at hb
    exact D.sadd ha hb
  smul := by
    intro i j a b ha hb
    obtain ⟨r, hr⟩ := ex_rep I a (i+j+1)
    obtain ⟨t, ht⟩ := ex_rep I b (i+j+1)
    rw [sh_eq D ha (hr.mono (by omega)), sh_eq D hb (ht.mono (by omega))]
    rw [mem_Fh' hr (by omega)] at ha
    rw [mem_Fh' ht (by omega)] at hb
    rw [sh_eq D ((mem_Fh' (hr.mul ht) (Nat.le_succ _)).2 (pow_mul_mem' _ ha hb)) (hr.mul ht)]
    exact D.smul ha hb
  szero := by
    intro j a ha
    obtain ⟨r, hr⟩ := ex_rep I a (j+1)
    rw [sh_eq D ha hr, mem_Fh hr]
    rw [mem_Fh' hr (by omega)] at ha
    exact D.szero ha
  shom := by
    intro j a ha
    obtain ⟨r, hr⟩ := ex_rep I a (j+1)
    rw [sh_eq D ha hr]
    rw [mem_Fh' hr (by omega)] at ha
    exact D.shom ha
  ssurj := by
    intro j f hf
    obtain ⟨r, h1, h2⟩ := D.ssurj hf
    have hm : algebraMap R (AdicCompletion I R) r ∈ Fh I j := (mem_Fh (rep_alg r j)).2 h1
    exact ⟨_, hm, by rw [sh_eq D hm (rep_alg r _), h2]⟩
  sC := by
    intro c
    have hm : algebraMap R (AdicCompletion I R) (D.κ c) ∈ Fh I 0 := (mem_Fh (rep_alg _ 0)).2 (by simp)
    rw [RingHom.comp_apply, sh_eq D hm (rep_alg _ _), D.sC]

end compl

/-! ### The associated graded ring -/
section graded
open Polynomial
variable {R : Type u} [CommRing R] (I : Ideal R)

abbrev Gr0 {R : Type u} [CommRing R] (I : Ideal R) : Type u :=
  reesAlgebra I ⧸ Ideal.map (algebraMap R (reesAlgebra I)) I

def Gr {R : Type u} [CommRing R] (I : Ideal R) : Type u := Gr0 I

noncomputable instance : CommRing (Gr I) := inferInstanceAs (CommRing (Gr0 I))

noncomputable def gmk : reesAlgebra I →+* Gr I :=
  (Ideal.Quotient.mk (Ideal.map (algebraMap R (reesAlgebra I)) I) : reesAlgebra I →+* Gr0 I)

lemma gmk_surj : Function.Surjective (gmk I) :=
  (Ideal.Quotient.mk_surjective : Function.Surjective
    (Ideal.Quotient.mk (Ideal.map (algebraMap R (reesAlgebra I)) I)))

lemma gmk_zero (f : reesAlgebra I) : gmk I f = 0 ↔ f ∈ Ideal.map (algebraMap R (reesAlgebra I)) I :=
  (Ideal.Quotient.eq_zero_iff_mem : Ideal.Quotient.mk (Ideal.map (algebraMap R (reesAlgebra I)) I) f = 0 ↔ _)

open Classical in
noncomputable def mon (j : ℕ) (a : R) : reesAlgebra I :=
  if h : a ∈ I^j then ⟨Polynomial.monomial j a, reesAlgebra.monomial_mem.2 h⟩ else 0

variable {I}
lemma mon_val {j : ℕ} {a : R} (h : a ∈ I^j) : (mon I j a : R[X]) = Polynomial.monomial j a := by
  rw [mon, dif_pos h]

variable (I)
noncomputable def io (j : ℕ) (a : R) : Gr I := gmk I (mon I j a)

variable {I}
lemma io_add {j : ℕ} {a b : R} (ha : a ∈ I^j) (hb : b ∈ I^j) : io I j (a+b) = io I j a + io I j b := by
  rw [io, io, io, ← map_add]; congr 1
  apply Subtype.ext
  rw [mon_val (add_mem ha hb), AddMemClass.coe_add, mon_val ha, mon_val hb, map_add]

lemma io_mul {i j : ℕ} {a b : R} (ha : a ∈ I^i) (hb : b ∈ I^j) : io I (i+j) (a*b) = io I i a * io I j b := by
  rw [io, io, io, ← map_mul]; congr 1
  apply Subtype.ext
  rw [mon_val (pow_mul_mem' _ ha hb), MulMemClass.coe_mul, mon_val ha, mon_val hb, Polynomial.monomial_mul_monomial]

lemma io_zero_arg (j : ℕ) : io I j 0 = 0 := by
  have := io_add (I := I) (j := j) (zero_mem _) (zero_mem _)
  rw [add_zero] at this
  exact left_eq_add.1 this

lemma map_le : Ideal.map (algebraMap R (reesAlgebra I)) I ≤
    { carrier := {f : reesAlgebra I | ∀ i, (f : R[X]).coeff i ∈ I^(i+1)}
      zero_mem' := fun i => by simp
      add_mem' := fun {a b} ha hb i => by
        rw [AddMemClass.coe_add, Polynomial.coeff_add]; exact add_mem (ha i) (hb i)
      smul_mem' := fun c f hf i => by
        rw [smul_eq_mul, MulMemClass.coe_mul, Polynomial.coeff_mul]
        refine Ideal.sum_mem _ fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp, add_assoc]
        exact pow_mul_mem' _ (c.2 p.1) (hf p.2) } := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha i
  show (Polynomial.C a).coeff i ∈ _
  rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h; simpa using ha
  · exact zero_mem _

lemma io_zero {j : ℕ} {a : R} (h : a ∈ I^(j+1)) : io I j a = 0 := by
  rw [pow_succ'] at h
  refine (Submodule.mul_induction_on (C := fun x => x ∈ I^j ∧ io I j x = 0) h ?_ ?_).2
  · intro r hr t ht
    refine ⟨Ideal.mul_mem_left _ _ ht, ?_⟩
    rw [io, gmk_zero]
    have : mon I j (r*t) = algebraMap R (reesAlgebra I) r * mon I j t := by
      apply Subtype.ext
      rw [mon_val (Ideal.mul_mem_left _ _ ht), MulMemClass.coe_mul, mon_val ht]
      show _ = Polynomial.C r * _
      rw [Polynomial.C_mul_monomial]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)
  · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨add_mem h1 h3, by rw [io_add h1 h3, h2, h4, add_zero]⟩

variable (I)
noncomputable def gH (j : ℕ) : AddSubmonoid (Gr I) where
  carrier := {x | ∃ a ∈ I^j, x = io I j a}
  zero_mem' := ⟨0, zero_mem _, (io_zero_arg j).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a+b, add_mem ha hb, (io_add ha hb).symm⟩

noncomputable def gB : Ideal (Gr I) := Ideal.span (gH I 1 : Set (Gr I))

variable {I}
lemma io_mem_pow {j : ℕ} {a : R} (h : a ∈ I^j) : io I j a ∈ gB I ^ j := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    have h' := h
    rw [pow_succ] at h'
    refine (Submodule.mul_induction_on (C := fun x => x ∈ I^(j+1) ∧ io I (j+1) x ∈ gB I ^ (j+1)) h' ?_ ?_).2
    · intro r hr t ht
      have ht1 : t ∈ I^1 := by rwa [pow_one]
      refine ⟨pow_mul_mem' _ hr ht1, ?_⟩
      rw [io_mul hr ht1]
      refine pow_mul_mem' _ (ih hr) ?_
      rw [pow_one]
      exact Ideal.subset_span ⟨t, ht1, rfl⟩
    · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
      exact ⟨add_mem h1 h3, by rw [io_add h1 h3]; exact add_mem h2 h4⟩

lemma gr_h0 (x : Gr I) : ∃ h ∈ gH I 0, x - h ∈ gB I := by
  obtain ⟨f, rfl⟩ := gmk_surj I x
  have hf : f = ∑ i ∈ (f : R[X]).support, mon I i ((f : R[X]).coeff i) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [(f : R[X]).as_sum_support]
    exact Finset.sum_congr rfl fun i _ => (mon_val (f.2 i)).symm
  rw [hf, map_sum]
  refine Finset.sum_induction _ (fun x : Gr I => ∃ h ∈ gH I 0, x - h ∈ gB I) ?_ ?_ ?_
  · rintro x y ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
    exact ⟨h+h', add_mem h1 h1', by rw [add_sub_add_comm]; exact add_mem h2 h2'⟩
  · exact ⟨0, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
  · intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨_, ⟨_, f.2 0, rfl⟩, by rw [io, sub_self]; exact zero_mem _⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [sub_zero]
      have h1 := io_mem_pow (f.2 i)
      have := Ideal.pow_le_pow_right (show 1 ≤ i from hi) h1
      rwa [pow_one] at this

lemma gr_split (j : ℕ) (x : Gr I) (hx : x ∈ gB I ^ j) : ∃ a ∈ I^j, x - io I j a ∈ gB I ^ (j+1) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := split_pow (gB I) (gH I) (by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a*b, pow_mul_mem' _ ha hb, (io_mul ha hb).symm⟩) rfl gr_h0 j x hx
  exact ⟨a, ha, h⟩

def gP (N : ℕ) (x : Gr I) : Prop :=
  ∃ f : reesAlgebra I, gmk I f = x ∧ ∀ i < N, (f : R[X]).coeff i ∈ I^(i+1)

lemma gP_add {N : ℕ} {x y : Gr I} (hx : gP N x) (hy : gP N y) : gP N (x+y) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  refine ⟨f+g, map_add _ _ _, fun i hi => ?_⟩
  rw [AddMemClass.coe_add, Polynomial.coeff_add]; exact add_mem (hf i hi) (hg i hi)

lemma gP_mul {M N : ℕ} {x y : Gr I} (hx : gP M x) (hy : gP N y) : gP (M+N) (x*y) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  refine ⟨f*g, map_mul _ _ _, fun i hi => ?_⟩
  rw [MulMemClass.coe_mul, Polynomial.coeff_mul]
  refine Ideal.sum_mem _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h : p.1 < M
  · rw [show i + 1 = (p.1+1) + p.2 by omega]
    exact pow_mul_mem' _ (hf _ h) (g.2 _)
  · rw [show i + 1 = p.1 + (p.2 + 1) by omega]
    exact pow_mul_mem' _ (f.2 _) (hg _ (by omega))

lemma gP_zeroN (x : Gr I) : gP 0 x := by
  obtain ⟨f, rfl⟩ := gmk_surj I x
  exact ⟨f, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

lemma gP_zero (N : ℕ) : gP N (0 : Gr I) := ⟨0, map_zero _, fun i _ => by simp⟩

lemma gB_gP (N : ℕ) (x : Gr I) (hx : x ∈ gB I ^ N) : gP N x := by
  induction N generalizing x with
  | zero => exact gP_zeroN x
  | succ N ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ (fun x y h1 h2 => gP_add h1 h2)
    intro a ha b hb
    refine gP_mul (ih a ha) ?_
    refine Submodule.span_induction (p := fun x _ => gP 1 x) ?_ (gP_zero 1) (fun x y _ _ h1 h2 => gP_add h1 h2) ?_ hb
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨mon I 1 a, rfl, fun i hi => ?_⟩
      rw [mon_val ha, Polynomial.coeff_monomial, if_neg (by omega)]; exact zero_mem _
    · intro a x _ h1
      have := gP_mul (gP_zeroN a) h1
      rwa [zero_add] at this

lemma io_mem_succ {j : ℕ} {a : R} (ha : a ∈ I^j) (h : io I j a ∈ gB I ^ (j+1)) : a ∈ I^(j+1) := by
  obtain ⟨f, h1, h2⟩ := gB_gP _ _ h
  rw [io, ← sub_eq_zero, ← map_sub, gmk_zero] at h1
  have h3 := map_le h1 j
  rw [AddSubgroupClass.coe_sub, Polynomial.coeff_sub, mon_val ha, Polynomial.coeff_monomial, if_pos rfl] at h3
  have := sub_mem (h2 j (Nat.lt_succ_self j)) h3
  rwa [sub_sub_cancel] at this

lemma io_one : io I 0 (1:R) = 1 := by
  rw [io, ← map_one (gmk I)]; congr 1
  apply Subtype.ext
  rw [mon_val (by simp)]; rfl

lemma gB_ne_top (hI : I ≠ ⊤) : gB I ≠ ⊤ := by
  intro h
  apply hI
  rw [Ideal.eq_top_iff_one] at h ⊢
  have := io_mem_succ (I := I) (j := 0) (a := 1) (by simp) (by rw [io_one, zero_add, pow_one]; exact h)
  simpa using this

lemma io_zero_eq (r : R) : io I 0 r = gmk I (algebraMap R (reesAlgebra I) r) := by
  rw [io]; congr 1
  apply Subtype.ext
  rw [mon_val (by simp)]; rfl

lemma pow_equiv {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T) (B : Ideal S) (J : Ideal T)
    (h : ∀ x, x ∈ B ↔ e x ∈ J) (j : ℕ) (x : S) : x ∈ B^j ↔ e x ∈ J^j := by
  have h1 : B = J.comap (e : S →+* T) := by ext x; exact h x
  have h2 : J = B.comap (e.symm : T →+* S) := by
    ext y; rw [Ideal.mem_comap, h]; simp
  constructor
  · intro hx
    rw [h1] at hx
    exact Ideal.le_comap_pow (e : S →+* T) j hx
  · intro hx
    rw [h2] at hx
    have := Ideal.le_comap_pow (e.symm : T →+* S) j hx
    rw [Ideal.mem_comap] at this
    simpa using this

variable {k : Type u} [Field k] [Algebra k R] {n d : ℕ} (ψ : Gr I ≃+* vero n d k)

noncomputable def tau0 : k →+* vero n d k :=
  (ψ : Gr I →+* vero n d k).comp ((gmk I).comp ((algebraMap R (reesAlgebra I)).comp (algebraMap k R)))

lemma tau0_eq (c : k) : tau0 ψ c = ψ (io I 0 (algebraMap k R c)) := by
  rw [io_zero_eq]; rfl

noncomputable def tau : k →+* k :=
  (constantCoeff (σ := Fin n) (R := k)).comp ((vero n d k).val.toRingHom.comp (tau0 ψ))

lemma tau_spec (c : k) : (ψ (io I 0 (algebraMap k R c)) : MvPolynomial (Fin n) k) = MvPolynomial.C (tau ψ c) := by
  rw [← tau0_eq]
  by_cases hc : c = 0
  · subst hc; simp
  · have h1 : IsUnit (((vero n d k).val.toRingHom.comp (tau0 ψ)) c) := (IsUnit.mk0 c hc).map _
    have h2 : IsUnit ((tau0 ψ c : vero n d k) : MvPolynomial (Fin n) k) := h1
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at h2
    obtain ⟨r, _, hr⟩ := h2
    rw [hr]
    congr 1
    show r = constantCoeff ((tau0 ψ c : vero n d k) : MvPolynomial (Fin n) k)
    rw [hr, constantCoeff_C]

lemma gr_const (hres : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ I) (x : Gr I) :
    ∃ c : k, x - io I 0 (algebraMap k R c) ∈ gB I := by
  obtain ⟨_, ⟨r, _, rfl⟩, hr⟩ := gr_h0 x
  obtain ⟨c, hc⟩ := hres r
  refine ⟨c, ?_⟩
  have e : r = algebraMap k R c + (r - algebraMap k R c) := by ring
  have : io I 0 r = io I 0 (algebraMap k R c) := by
    have h2 : io I 0 (r - algebraMap k R c) = 0 := io_zero (j := 0) (by rw [zero_add, pow_one]; exact hc)
    have h3 := io_add (I := I) (j := 0) (a := algebraMap k R c) (b := r - algebraMap k R c) (by simp) (by simp)
    rw [h2, add_zero, ← e] at h3
    exact h3
  rwa [this] at hr

lemma tau_bij (hI : I ≠ ⊤) (hres : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ I) :
    Function.Bijective (tau ψ) := by
  refine ⟨(tau ψ).injective, fun c0 => ?_⟩
  obtain ⟨a, ha⟩ := gr_const hres (ψ.symm ⟨MvPolynomial.C c0, vC_mem c0⟩)
  refine ⟨a, ?_⟩
  by_contra hne
  apply gB_ne_top hI
  refine Ideal.eq_top_of_isUnit_mem _ ha ?_
  have h1 : ψ (ψ.symm ⟨MvPolynomial.C c0, vC_mem c0⟩ - io I 0 (algebraMap k R a)) =
      algebraMap k (vero n d k) (c0 - tau ψ a) := by
    rw [map_sub, RingEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub, tau_spec]
    show _ = MvPolynomial.C (c0 - tau ψ a)
    rw [map_sub]
  have h2 : IsUnit (algebraMap k (vero n d k) (c0 - tau ψ a)) :=
    (IsUnit.mk0 _ (sub_ne_zero.2 (Ne.symm hne))).map _
  rw [← h1] at h2
  exact (MulEquiv.isUnit_map ψ).1 h2

noncomputable def toRData (hd : 0 < d) (hI : I ≠ ⊤) (hres : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ I)
    (hψ : ∀ x, x ∈ gB I ↔ ψ x ∈ vJ n d k) : RData k n d I :=
  have hψ' := pow_equiv ψ _ _ hψ
  have hio : ∀ {j : ℕ} {a : R}, a ∈ I^j → ψ (io I j a) ∈ vJ n d k ^ j := fun h => (hψ' _ _).1 (io_mem_pow h)
  { κ := (algebraMap k R).comp (RingEquiv.ofBijective (tau ψ) (tau_bij ψ hI hres)).symm.toRingHom
    s := fun j a => lead d j (ψ (io I j a))
    sadd := by
      intro j a b ha hb
      rw [io_add ha hb, map_add, lead_add]
    smul := by
      intro i j a b ha hb
      rw [io_mul ha hb, map_mul, lead_mul hd (hio ha) (hio hb)]
    szero := by
      intro j a ha
      rw [lead_eq_zero_iff hd (hio ha), ← hψ']
      exact ⟨io_mem_succ ha, fun h => by rw [io_zero h]; exact zero_mem _⟩
    shom := fun {j a} _ => homogeneousComponent_isHomogeneous _ _
    ssurj := by
      intro j f hf
      obtain ⟨x, rfl, hx⟩ := hom_mem j f hf
      obtain ⟨a, ha, h⟩ := gr_split j (ψ.symm x) ((hψ' _ _).2 (by rwa [RingEquiv.apply_symm_apply]))
      refine ⟨a, ha, ?_⟩
      have h2 := (hψ' _ _).1 h
      rw [map_sub, RingEquiv.apply_symm_apply] at h2
      refine lead_eq hd hf ?_
      rw [← neg_sub]; exact neg_mem h2
    sC := by
      intro c
      rw [RingHom.comp_apply, lead, tau_spec]
      have : tau ψ ((RingEquiv.ofBijective (tau ψ) (tau_bij ψ hI hres)).symm.toRingHom c) = c :=
        (RingEquiv.ofBijective (tau ψ) (tau_bij ψ hI hres)).apply_symm_apply c
      rw [this, zero_mul]
      exact homogeneousComponent_eq_self (isHomogeneous_C _ c) }

end graded
end OMA.Aux275215
namespace OMA.Aux275215
open MvPolynomial

section nf
variable {k : Type u} [Field k] {n d : ℕ}

noncomputable def vC (n d : ℕ) {k : Type u} [Field k] (c : k) : vero n d k := ⟨C c, vC_mem c⟩

lemma vC_mul (a b : k) : vC n d (a*b) = vC n d a * vC n d b := Subtype.ext (C_mul)
lemma vC_sub (a b : k) : vC n d (a-b) = vC n d a - vC n d b := Subtype.ext (C_sub _ _ _)
lemma vC_one : vC n d (1:k) = 1 := rfl
lemma vC_zero : vC n d (0:k) = 0 := Subtype.ext C_0
lemma vC_pow (a : k) (m : ℕ) : vC n d (a^m) = vC n d a ^ m := Subtype.ext (by simp [vC])

noncomputable def vm (d : ℕ) (k : Type u) [Field k] (α : Ex n) (h : α.degree = d) : vero n d k :=
  ⟨monomial α 1, Algebra.subset_adjoin (isHomogeneous_monomial _ h)⟩

noncomputable def xd (d : ℕ) (k : Type u) [Field k] (i : Fin n) : vero n d k :=
  vm d k (Finsupp.single i d) (Finsupp.degree_single _ _)

lemma const_mem {N : Ideal (vero n d k)} (hN : N ≠ ⊤) {c : k} (h : vC n d c ∈ N) : c = 0 := by
  by_contra hc
  apply hN
  rw [Ideal.eq_top_iff_one]
  have := Ideal.mul_mem_left N (vC n d c⁻¹) h
  rw [← vC_mul, inv_mul_cancel₀ hc, vC_one] at this
  exact this

/-- induction on the Veronese ring -/
lemma vero_ind (P : vero n d k → Prop) (hC : ∀ c, P (vC n d c)) (hadd : ∀ x y, P x → P y → P (x+y))
    (hmul : ∀ x y, P x → P y → P (x*y)) (hm : ∀ α h, P (vm d k α h)) : ∀ x, P x := by
  rintro ⟨f, hf⟩
  refine Algebra.adjoin_induction (p := fun f hf => P ⟨f, hf⟩) ?_ hC ?_ ?_ hf
  · intro f hf
    have key : ∃ x : vero n d k, (x : MvPolynomial (Fin n) k) = f ∧ P x := by
      rw [f.as_sum]
      refine Finset.sum_induction _ (fun f => ∃ x : vero n d k, (x : MvPolynomial (Fin n) k) = f ∧ P x) ?_ ?_ ?_
      · rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
        exact ⟨x+y, rfl, hadd _ _ hx hy⟩
      · exact ⟨0, rfl, by rw [← vC_zero]; exact hC 0⟩
      · intro ν hν
        have hd : ν.degree = d := by
          by_contra hc
          exact (mem_support_iff.1 hν) (IsHomogeneous.coeff_eq_zero hf hc)
        refine ⟨vC n d (coeff ν f) * vm d k ν hd, ?_, hmul _ _ (hC _) (hm _ _)⟩
        show C (coeff ν f) * monomial ν 1 = _
        rw [C_mul_monomial, mul_one]
    obtain ⟨x, hx, hP⟩ := key
    have : x = ⟨f, Algebra.subset_adjoin hf⟩ := Subtype.ext hx
    rw [← this]; exact hP
  · intro f g hf hg h1 h2; exact hadd _ _ h1 h2
  · intro f g hf hg h1 h2; exact hmul _ _ h1 h2

lemma vm_coe (α : Ex n) (h : α.degree = d) : ((vm d k α h : vero n d k) : MvPolynomial (Fin n) k) = monomial α 1 := rfl

lemma xd_prod (α : Ex n) (h : α.degree = d) : vm d k α h ^ d = ∏ m, xd d k m ^ α m := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, vm_coe, SubmonoidClass.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow, xd, vm_coe, monomial_pow, one_pow]
  rw [← monomial_sum_one]
  have e : d • α = ∑ i, α i • (Finsupp.single i d : Ex n) := by
    ext m
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · simp [mul_comm]
    · intro b _ hb; simp [Finsupp.single_eq_of_ne hb.symm]
    · simp
  rw [e]

lemma um_prod (hd : 0 < d) (i : Fin n) (α : Ex n) (h : α.degree = d) :
    vm d k α h * vm d k (GrData.um d i i) (GrData.um_deg hd i i) ^ (d-1) =
      ∏ m, vm d k (GrData.um d i m) (GrData.um_deg hd i m) ^ α m := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, vm_coe, vm_coe, SubmonoidClass.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow, vm_coe, monomial_pow, one_pow, monomial_mul, one_mul]
  rw [← monomial_sum_one]
  congr 1
  have e : ∑ m, α m • GrData.um d i m = (∑ m, α m) • (Finsupp.single i (d-1) : Ex n) + ∑ m, α m • (Finsupp.single m 1 : Ex n) := by
    simp only [GrData.um, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
  have e2 : ∑ m, α m • (Finsupp.single m 1 : Ex n) = α := by
    ext m
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Finsupp.single_eq_of_ne hb.symm]
    · simp
  have e3 : ∑ m, α m = d := by rw [← h, Finsupp.degree_eq_sum]
  rw [e, e2, e3, GrData.um_self hd, add_comm, Finsupp.smul_single, Finsupp.smul_single]
  simp [mul_comm]

lemma nf_origin (hd : 0 < d) (N : Ideal (vero n d k)) (hN : N ≠ ⊤) (hc : ∀ y, ∃ c : k, y - vC n d c ∈ N)
    (hx : ∀ i, xd d k i ∈ N) (y : vero n d k) : y ∈ N ↔ y ∈ vJ n d k := by
  have hm : ∀ (α : Ex n) h, vm d k α h ∈ N := by
    intro α h
    obtain ⟨c, hc⟩ := hc (vm d k α h)
    have h1 : vm d k α h ^ d ∈ N := by
      rw [xd_prod]
      have : ∃ m, α m ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have : α = 0 := by ext m; simp [hcon m]
        rw [this] at h; simp at h; omega
      obtain ⟨m, hm⟩ := this
      exact Ideal.mem_of_dvd N ((dvd_pow_self _ hm).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ m))) (hx m)
    have h2 : vm d k α h ^ d - vC n d c ^ d ∈ N := Ideal.mem_of_dvd N (sub_dvd_pow_sub_pow _ _ d) hc
    have h3 := sub_mem h1 h2
    rw [sub_sub_cancel, ← vC_pow] at h3
    have h4 := const_mem hN h3
    have h5 : c = 0 := by simpa [hd.ne'] using h4
    rw [h5, vC_zero, sub_zero] at hc
    exact hc
  have hJ : vJ n d k ≤ N := by
    refine Ideal.span_le.2 fun f hf => ?_
    have key : ∃ x : vero n d k, (x : MvPolynomial (Fin n) k) = f ∧ x ∈ N := by
      rw [(f : MvPolynomial (Fin n) k).as_sum]
      refine Finset.sum_induction _ (fun f => ∃ x : vero n d k, (x : MvPolynomial (Fin n) k) = f ∧ x ∈ N) ?_ ?_ ?_
      · rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
        exact ⟨x+y, rfl, add_mem hx hy⟩
      · exact ⟨0, rfl, zero_mem _⟩
      · intro ν hν
        have hd : ν.degree = d := by
          by_contra hc
          exact (mem_support_iff.1 hν) (IsHomogeneous.coeff_eq_zero hf (by rwa [one_mul]))
        refine ⟨vC n d (coeff ν (f : MvPolynomial (Fin n) k)) * vm d k ν hd, ?_, Ideal.mul_mem_left _ _ (hm _ _)⟩
        show C _ * monomial ν 1 = _
        rw [C_mul_monomial, mul_one]
    obtain ⟨x, hx, hP⟩ := key
    rw [← Subtype.ext hx]; exact hP
  refine ⟨fun hy => ?_, fun hy => hJ hy⟩
  have h1 : y - vC n d _ ∈ vJ n d k := vsub y
  have h2 := sub_mem hy (hJ h1)
  rw [sub_sub_cancel] at h2
  rw [const_mem hN h2, vC_zero, sub_zero] at h1
  exact h1

/-- translation automorphism when the Veronese ring is a polynomial ring -/
lemma translate (hd : 0 < d) (hdn : d = 1 ∨ n ≤ 1) (lam : Fin n → k) :
    ∃ θ : vero n d k ≃+* vero n d k, ∀ i, θ.symm (xd d k i) = xd d k i - vC n d (lam i) := by
  have hXd : ∀ i, (xd d k i : MvPolynomial (Fin n) k) = X i ^ d := by
    intro i; rw [xd, vm_coe, X_pow_eq_monomial]
  have hmem : ∀ f : MvPolynomial (Fin n) k, expand d f ∈ vero n d k := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [expand_C]; exact vC_mem a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, expand_X, ← hXd]; exact mul_mem hp (xd d k i).2
  have hsurj : ∀ x : vero n d k, ∃ f, expand d f = (x : MvPolynomial (Fin n) k) := by
    refine vero_ind _ ?_ ?_ ?_ ?_
    · intro c; exact ⟨C c, expand_C _ c⟩
    · rintro x y ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f+g, by rw [map_add, hf, hg]; rfl⟩
    · rintro x y ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f*g, by rw [map_mul, hf, hg]; rfl⟩
    · intro α h
      rcases hdn with rfl | hn
      · exact ⟨monomial α 1, by rw [expand_one_apply]; rfl⟩
      · have : ∃ i, α i ≠ 0 := by
          by_contra hcon
          push Not at hcon
          have : α = 0 := by ext m; simp [hcon m]
          rw [this] at h; simp at h; omega
        obtain ⟨i, _⟩ := this
        have hα : α = Finsupp.single i d := by
          have hs : ∀ m, m = i := fun m => Fin.ext (by have := m.2; have := i.2; omega)
          have h2 : d = α i := by
            rw [← h, Finsupp.degree_eq_sum]
            exact Fintype.sum_eq_single i fun m hm => absurd (hs m) hm
          ext m
          rw [hs m, Finsupp.single_eq_same, h2]
        subst hα
        exact ⟨X i, by rw [expand_X, X_pow_eq_monomial]; rfl⟩
  let e0 : MvPolynomial (Fin n) k →+* vero n d k := (expand d : MvPolynomial (Fin n) k →ₐ[k] _).toRingHom.codRestrict (vero n d k) hmem
  have he0 : ∀ f, (e0 f : MvPolynomial (Fin n) k) = expand d f := fun f => rfl
  let E : MvPolynomial (Fin n) k ≃+* vero n d k := RingEquiv.ofBijective e0
    ⟨fun f g h => expand_injective hd (by rw [← he0, ← he0, h]), fun x => by
      obtain ⟨f, hf⟩ := hsurj x
      exact ⟨f, Subtype.ext hf⟩⟩
  have hE : ∀ i, E (X i) = xd d k i := by
    intro i; apply Subtype.ext; rw [hXd]; exact (he0 _).trans (expand_X _ i)
  have hEC : ∀ c, E (C c) = vC n d c := by
    intro c; apply Subtype.ext; exact (he0 _).trans (expand_C _ c)
  let T : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k := AlgEquiv.ofAlgHom
    (aeval fun i => X i + C (lam i)) (aeval fun i => X i - C (lam i))
    (by ext i : 1; simp [algebraMap_eq]) (by ext i : 1; simp [algebraMap_eq])
  have hT : ∀ i, T.symm (X i) = X i - C (lam i) := fun i => by simp [T]
  refine ⟨(E.symm.trans T.toRingEquiv).trans E, fun i => ?_⟩
  show E (T.symm (E.symm (xd d k i))) = _
  rw [← hE, RingEquiv.symm_apply_apply, hT, map_sub, hEC]

lemma lead_vC_mul (c : k) (x : vero n d k) : lead d 1 (vC n d c * x) = C c * lead d 1 x :=
  homogeneousComponent_C_mul _ _ _

lemma lead_vC (hd : 0 < d) (c : k) : lead d 1 (vC n d c) = 0 := by
  ext ν
  rw [lead, coeff_homogeneousComponent]
  split_ifs with h
  · show coeff ν (C c) = _
    rw [coeff_C, if_neg]
    · simp
    · rintro rfl; simp at h; omega
  · simp

lemma lead_prod (hd : 0 < d) (x y : vero n d k) : ∃ a b : k, lead d 1 (x*y) = C a * lead d 1 y + C b * lead d 1 x := by
  set a := constantCoeff (x : MvPolynomial (Fin n) k)
  set b := constantCoeff (y : MvPolynomial (Fin n) k)
  have h1 : x - vC n d a ∈ vJ n d k := vsub x
  have h2 : y - vC n d b ∈ vJ n d k := vsub y
  refine ⟨a, b, ?_⟩
  have e : x * y = (vC n d a * y + vC n d b * x) + (vC n d (-(a*b)) + (x - vC n d a) * (y - vC n d b)) := by
    have : vC n d (-(a*b)) = - (vC n d a * vC n d b) := by rw [← vC_mul, ← zero_sub, vC_sub, vC_zero, zero_sub]
    rw [this]; ring
  have h3 : (x - vC n d a) * (y - vC n d b) ∈ vJ n d k ^ (1+1) := by
    rw [pow_add, pow_one]; exact Ideal.mul_mem_mul h1 h2
  rw [e, lead_add, lead_add, lead_add, lead_vC_mul, lead_vC_mul, lead_vC hd, lead_zero_of hd h3, add_zero, add_zero]

/-- the Veronese ring is not generated by `n` elements -/
lemma not_gen (hd : 2 ≤ d) (hn : 2 ≤ n) (s : Fin n → vero n d k)
    (hs : Algebra.adjoin k (Set.range s) = ⊤) : False := by
  have hd0 : 0 < d := by omega
  let V : Submodule k (MvPolynomial (Fin n) k) := Submodule.span k (Set.range fun m => lead d 1 (s m))
  have hV : ∀ x : vero n d k, lead d 1 x ∈ V := by
    intro x
    have hx : x ∈ Algebra.adjoin k (Set.range s) := by rw [hs]; trivial
    refine Algebra.adjoin_induction (p := fun x _ => lead d 1 x ∈ V) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, rfl⟩; exact Submodule.subset_span ⟨m, rfl⟩
    · intro c
      have : lead d 1 (algebraMap k (vero n d k) c) = 0 := lead_vC hd0 c
      rw [this]; exact zero_mem _
    · intro x y _ _ h1 h2; rw [lead_add]; exact add_mem h1 h2
    · intro x y _ _ h1 h2
      obtain ⟨a, b, h⟩ := lead_prod hd0 x y
      rw [h, C_mul', C_mul']
      exact add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h1)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let g : Option (Fin n) → Ex n := fun o => o.elim (Finsupp.single i0 (d-1) + Finsupp.single i1 1) (fun i => Finsupp.single i d)
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have hgd : ∀ o, (g o).degree = d := by
    rintro (_ | i)
    · show (Finsupp.single i0 (d-1) + Finsupp.single i1 1 : Ex n).degree = d
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
    · exact Finsupp.degree_single _ _
  have hne : ∀ i, (Finsupp.single i0 (d-1) + Finsupp.single i1 1 : Ex n) ≠ Finsupp.single i d := by
    intro i h
    have a0 := DFunLike.congr_fun h i0
    have a1 := DFunLike.congr_fun h i1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
      Finsupp.single_eq_of_ne h01.symm] at a0 a1
    by_cases hi : i = i0
    · subst hi; rw [Finsupp.single_eq_of_ne h01.symm] at a1; omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hi)] at a0; omega
  have hg : Function.Injective g := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (hne j)
    · exact absurd h.symm (hne i)
    · have : (Finsupp.single i d : Ex n) = Finsupp.single j d := h
      rw [Finsupp.single_left_inj hd0.ne'] at this
      rw [this]
  have hli : LinearIndependent k (fun o => (monomial (g o) (1:k) : MvPolynomial (Fin n) k)) := by
    have := (basisMonomials (Fin n) k).linearIndependent.comp g hg
    simpa [Function.comp_def] using this
  have hsub : Set.range (fun o => (monomial (g o) (1:k) : MvPolynomial (Fin n) k)) ≤
      (Submodule.span k (Set.range fun m => lead d 1 (s m)) : Set (MvPolynomial (Fin n) k)) := by
    rintro _ ⟨o, rfl⟩
    have h1 := hV (vm d k (g o) (hgd o))
    have h2 : lead d 1 (vm d k (g o) (hgd o)) = monomial (g o) 1 := by
      rw [lead, vm_coe]
      exact homogeneousComponent_eq_self (isHomogeneous_monomial _ (by rw [hgd, one_mul]))
    rw [h2] at h1
    exact h1
  classical
  have h1 := linearIndependent_le_span' _ hli _ hsub
  have h2 : Fintype.card (Set.range fun m => lead d 1 (s m)) ≤ n := by
    have := Fintype.card_range_le (fun m => lead d 1 (s m))
    simpa using this
  rw [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1
  have h3 := Nat.cast_le.1 h1
  omega

/-- an ideal off the origin is generated by `n` elements -/
lemma nf_gen (hd : 0 < d) (N : Ideal (vero n d k)) (hN : N ≠ ⊤) (hc : ∀ y, ∃ c : k, y - vC n d c ∈ N)
    (i : Fin n) (hi : xd d k i ∉ N) : ∃ g : Fin n → vero n d k, N = Ideal.span (Set.range g) := by
  choose mu hmu using fun m => hc (vm d k (GrData.um d i m) (GrData.um_deg hd i m))
  have hii : vm d k (GrData.um d i i) (GrData.um_deg hd i i) = xd d k i := by
    apply Subtype.ext; rw [xd, vm_coe, vm_coe, GrData.um_self hd]
  have hmui : mu i ≠ 0 := by
    intro h
    have := hmu i
    rw [h, vC_zero, sub_zero, hii] at this
    exact hi this
  let g : Fin n → vero n d k := fun m => vm d k (GrData.um d i m) (GrData.um_deg hd i m) - vC n d (mu m)
  refine ⟨g, ?_⟩
  set Q := Ideal.span (Set.range g) with hQ
  have hQN : Q ≤ N := Ideal.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hmu m)
  have hq : ∀ m, Ideal.Quotient.mk Q (vm d k (GrData.um d i m) (GrData.um_deg hd i m)) = Ideal.Quotient.mk Q (vC n d (mu m)) :=
    fun m => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨m, rfl⟩)
  have key : ∀ y : vero n d k, ∃ c : k, Ideal.Quotient.mk Q y = Ideal.Quotient.mk Q (vC n d c) := by
    refine vero_ind _ ?_ ?_ ?_ ?_
    · intro c; exact ⟨c, rfl⟩
    · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      have : vC n d (a+b) = vC n d a + vC n d b := Subtype.ext C_add
      rw [this, map_add, map_add, ha, hb]
    · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a*b, by rw [vC_mul, map_mul, map_mul, ha, hb]⟩
    · intro α h
      have h1 := congrArg (Ideal.Quotient.mk Q) (um_prod (k := k) hd i α h)
      rw [map_mul, map_pow, hq, map_prod] at h1
      simp only [map_pow, hq] at h1
      have h2 : ∃ c : k, ∏ m, (Ideal.Quotient.mk Q (vC n d (mu m))) ^ α m = Ideal.Quotient.mk Q (vC n d c) := by
        refine Finset.prod_induction _ (fun z => ∃ c : k, z = Ideal.Quotient.mk Q (vC n d c)) ?_ ?_ ?_
        · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a*b, by rw [vC_mul, map_mul]⟩
        · exact ⟨1, by rw [vC_one, map_one]⟩
        · intro m _; exact ⟨mu m ^ α m, by rw [vC_pow, map_pow]⟩
      obtain ⟨c, hc⟩ := h2
      refine ⟨c * (mu i ^ (d-1))⁻¹, ?_⟩
      rw [vC_mul, map_mul, ← hc, ← h1, mul_assoc, ← map_pow, ← vC_pow, ← map_mul, ← vC_mul,
        mul_inv_cancel₀ (pow_ne_zero _ hmui), vC_one, map_one, mul_one]
  refine le_antisymm (fun y hy => ?_) hQN
  obtain ⟨c, hc⟩ := key y
  rw [Ideal.Quotient.eq] at hc
  have h2 := sub_mem hy (hQN hc)
  rw [sub_sub_cancel] at h2
  rw [const_mem hN h2, vC_zero, sub_zero] at hc
  exact hc

variable {R : Type u} [CommRing R] {I : Ideal R} [Algebra k R] (ψ : Gr I ≃+* vero n d k)

lemma psi_const (hres : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ I) (y : vero n d k) :
    ∃ c : k, y - vC n d c ∈ (gB I).comap (ψ.symm : vero n d k →+* Gr I) := by
  obtain ⟨c, hc⟩ := gr_const hres (ψ.symm y)
  refine ⟨tau ψ c, ?_⟩
  have h : vC n d (tau ψ c) = ψ (io I 0 (algebraMap k R c)) := Subtype.ext (tau_spec ψ c).symm
  rw [Ideal.mem_comap, h, map_sub]
  simpa using hc

lemma psi_ne_top (hI : I ≠ ⊤) : (gB I).comap (ψ.symm : vero n d k →+* Gr I) ≠ ⊤ :=
  Ideal.comap_ne_top _ (gB_ne_top hI)

lemma gr_ind (P : Gr I → Prop) (hadd : ∀ x y, P x → P y → P (x+y)) (h0 : P 0)
    (h : ∀ j a, a ∈ I^j → P (io I j a)) (x : Gr I) : P x := by
  obtain ⟨f, rfl⟩ := gmk_surj I x
  have hf : f = ∑ i ∈ (f : Polynomial R).support, mon I i ((f : Polynomial R).coeff i) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [(f : Polynomial R).as_sum_support]
    exact Finset.sum_congr rfl fun i _ => (mon_val (f.2 i)).symm
  rw [hf, map_sum]
  exact Finset.sum_induction _ P hadd h0 fun i _ => h i _ (f.2 i)

lemma off_origin (hd : 2 ≤ d) (hn : 2 ≤ n) (hI : I ≠ ⊤) (hfg : I.FG) (hjac : I ≤ Ideal.jacobson ⊥)
    (hres : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ I)
    (i : Fin n) (hi : xd d k i ∉ (gB I).comap (ψ.symm : vero n d k →+* Gr I)) : False := by
  obtain ⟨g, hg⟩ := nf_gen (by omega) _ (psi_ne_top ψ hI) (psi_const ψ hres) i hi
  have hgB : ∀ m, ψ.symm (g m) ∈ gB I := by
    intro m
    have : g m ∈ (gB I).comap (ψ.symm : vero n d k →+* Gr I) := by rw [hg]; exact Ideal.subset_span ⟨m, rfl⟩
    exact this
  have : ∀ m, ∃ r ∈ I, ψ.symm (g m) - io I 1 r ∈ gB I ^ 2 := by
    intro m
    obtain ⟨r, h1, h2⟩ := gr_split 1 (ψ.symm (g m)) (by rw [pow_one]; exact hgB m)
    exact ⟨r, by rwa [pow_one] at h1, h2⟩
  choose r hrI hr using this
  have hr1 : ∀ m, r m ∈ I^1 := fun m => by rw [pow_one]; exact hrI m
  have hsp : I ≤ Ideal.span (Set.range r) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac ?_
    intro a ha
    have ha1 : a ∈ I^1 := by rwa [pow_one]
    have h1 := io_mem_pow ha1
    rw [pow_one] at h1
    have h2 : ψ (io I 1 a) ∈ Ideal.span (Set.range g) := by
      rw [← hg, Ideal.mem_comap]
      simpa using h1
    rw [Ideal.mem_span_range_iff_exists_fun] at h2
    obtain ⟨c, hc⟩ := h2
    choose t ht ht2 using fun m => gr_h0 (ψ.symm (c m))
    choose t' ht' using ht
    have hcc : io I 1 a = ∑ m, ψ.symm (c m) * ψ.symm (g m) := by
      rw [← ψ.symm_apply_apply (io I 1 a), ← hc, map_sum]
      simp only [map_mul]
    have hsum : ∀ s : Finset (Fin n), (∑ m ∈ s, t' m * r m) ∈ I^1 ∧
        io I 1 (∑ m ∈ s, t' m * r m) = ∑ m ∈ s, t m * io I 1 (r m) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp [io_zero_arg]
      | insert m s hm ih =>
        have h3 : t' m * r m ∈ I^1 := Ideal.mul_mem_left _ _ (hr1 m)
        rw [Finset.sum_insert hm, Finset.sum_insert hm]
        refine ⟨add_mem h3 ih.1, ?_⟩
        rw [io_add h3 ih.1, ih.2]
        congr 1
        have := io_mul (I := I) (i := 0) (j := 1) (a := t' m) (b := r m) (by simp) (hr1 m)
        rw [zero_add] at this
        rw [this, ← (ht' m).2]
    obtain ⟨hs1, hs2⟩ := hsum Finset.univ
    have hd2 : a - ∑ m, t' m * r m ∈ I^(1+1) := by
      refine io_mem_succ (sub_mem ha1 hs1) ?_
      have e1 : io I 1 (a - ∑ m, t' m * r m) = io I 1 a - io I 1 (∑ m, t' m * r m) := by
        have := io_add (I := I) (sub_mem ha1 hs1) hs1
        rw [sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      rw [e1, hs2, hcc, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun m _ => ?_
      have e2 : ψ.symm (c m) * ψ.symm (g m) - t m * io I 1 (r m) =
        (ψ.symm (c m) - t m) * ψ.symm (g m) + t m * (ψ.symm (g m) - io I 1 (r m)) := by ring
      rw [e2]
      refine add_mem ?_ (Ideal.mul_mem_left _ _ (hr m))
      rw [pow_add, pow_one]
      exact Ideal.mul_mem_mul (ht2 m) (hgB m)
    have e : a = (∑ m, t' m * r m) + (a - ∑ m, t' m * r m) := by ring
    rw [e]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
    · rw [pow_add, pow_one] at hd2
      exact hd2
  let s : Fin n → vero n d k := fun m => ψ (io I 1 (r m))
  let W := Algebra.adjoin k (Set.range s)
  have hW : ∀ j a, a ∈ I^j → ψ (io I j a) ∈ W := by
    intro j
    induction j with
    | zero =>
      intro a _
      obtain ⟨c, hc⟩ := hres a
      have h2 : io I 0 (a - algebraMap k R c) = 0 := io_zero (j := 0) (by rw [zero_add, pow_one]; exact hc)
      have h3 := io_add (I := I) (j := 0) (a := algebraMap k R c) (b := a - algebraMap k R c) (by simp) (by simp)
      rw [h2, add_zero, add_sub_cancel] at h3
      have h : vC n d (tau ψ c) = ψ (io I 0 (algebraMap k R c)) := Subtype.ext (tau_spec ψ c).symm
      rw [h3, ← h]
      exact W.algebraMap_mem _
    | succ j ih =>
      intro a ha
      rw [pow_succ] at ha
      refine (Submodule.mul_induction_on (C := fun a => a ∈ I^(j+1) ∧ ψ (io I (j+1) a) ∈ W) ha ?_ ?_).2
      · intro a ha b hb
        have hb1 : b ∈ I^1 := by rwa [pow_one]
        refine ⟨pow_mul_mem' _ ha hb1, ?_⟩
        refine (Submodule.span_induction (p := fun b _ => b ∈ I^1 ∧ ∀ a ∈ I^j, ψ (io I (j+1) (a*b)) ∈ W) ?_ ?_ ?_ ?_ (hsp hb)).2 a ha
        · rintro _ ⟨m, rfl⟩
          refine ⟨hr1 m, fun a ha => ?_⟩
          rw [io_mul ha (hr1 m), map_mul]
          exact mul_mem (ih a ha) (Algebra.subset_adjoin ⟨m, rfl⟩)
        · refine ⟨zero_mem _, fun a _ => ?_⟩
          rw [mul_zero, io_zero_arg, map_zero]; exact zero_mem _
        · rintro x y _ _ ⟨h1, h2⟩ ⟨h3, h4⟩
          refine ⟨add_mem h1 h3, fun a ha => ?_⟩
          rw [mul_add, io_add (pow_mul_mem' _ ha h1) (pow_mul_mem' _ ha h3), map_add]
          exact add_mem (h2 a ha) (h4 a ha)
        · rintro c x _ ⟨h1, h2⟩
          refine ⟨Ideal.mul_mem_left _ _ h1, fun a ha => ?_⟩
          rw [smul_eq_mul, ← mul_assoc]
          exact h2 _ (Ideal.mul_mem_right _ _ ha)
      · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨add_mem h1 h3, ?_⟩
        rw [io_add h1 h3, map_add]; exact add_mem h2 h4
  refine not_gen hd hn s ?_
  rw [eq_top_iff]
  rintro y -
  rw [← ψ.apply_symm_apply y]
  refine gr_ind (fun x => ψ x ∈ W) ?_ ?_ hW _
  · intro x y h1 h2; show ψ (x+y) ∈ W; rw [map_add]; exact add_mem h1 h2
  · show ψ 0 ∈ W; rw [map_zero]; exact zero_mem _

include ψ in
lemma normalise (hd : 0 < d) (hI : I ≠ ⊤) (hfg : I.FG) (hjac : I ≤ Ideal.jacobson ⊥)
    (hres : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ I) :
    ∃ ψ' : Gr I ≃+* vero n d k, ∀ x, x ∈ gB I ↔ ψ' x ∈ vJ n d k := by
  have main : ∀ ψ' : Gr I ≃+* vero n d k, (∀ i, xd d k i ∈ (gB I).comap (ψ'.symm : vero n d k →+* Gr I)) →
      ∀ x, x ∈ gB I ↔ ψ' x ∈ vJ n d k := by
    intro ψ' h x
    rw [← nf_origin hd _ (psi_ne_top ψ' hI) (psi_const ψ' hres) h, Ideal.mem_comap]
    simp
  by_cases hx : ∀ i, xd d k i ∈ (gB I).comap (ψ.symm : vero n d k →+* Gr I)
  · exact ⟨ψ, main ψ hx⟩
  · by_cases hdn : d = 1 ∨ n ≤ 1
    · choose lam hlam using fun i => psi_const ψ hres (xd d k i)
      obtain ⟨θ, hθ⟩ := translate hd hdn lam
      refine ⟨ψ.trans θ, main _ fun i => ?_⟩
      show ψ.symm (θ.symm (xd d k i)) ∈ gB I
      rw [hθ]
      exact hlam i
    · push Not at hx hdn
      obtain ⟨i, hi⟩ := hx
      exact (off_origin ψ (by omega) (by omega) hI hfg hjac hres i hi).elim

lemma vJ_eq (hd : 0 < d) : Ideal.comap (Subalgebra.val (vero n d k))
    (RingHom.ker (MvPolynomial.aeval (fun _ : Fin n => (0 : k))).toRingHom) = vJ n d k := by
  have hker : ∀ x : vero n d k, x ∈ Ideal.comap (Subalgebra.val (vero n d k))
    (RingHom.ker (MvPolynomial.aeval (fun _ : Fin n => (0 : k))).toRingHom) ↔
      constantCoeff (x : MvPolynomial (Fin n) k) = 0 := by
    intro x
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have : (aeval (fun _ : Fin n => (0:k))).toRingHom ((vero n d k).val x) = constantCoeff (x : MvPolynomial (Fin n) k) := by
      show aeval (fun _ : Fin n => (0:k)) (x : MvPolynomial (Fin n) k) = _
      rw [aeval_zero']; simp
    rw [this]
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 fun x hx => ?_)
  · rw [hker] at hx
    have h1 : x - vC n d _ ∈ vJ n d k := vsub x
    rw [hx, vC_zero, sub_zero] at h1
    exact h1
  · refine (hker x).2 ?_
    rw [constantCoeff_eq]
    exact IsHomogeneous.coeff_eq_zero hx (by simp; omega)

end nf

theorem solve (k : Type u) [Field k] (n d : ℕ) (hd : 0 < d)
    (R : Type u) [CommRing R] [Algebra k R] [IsNoetherianRing R] [IsLocalRing R]
    (hs : Function.Surjective (algebraMap k (IsLocalRing.ResidueField R)))
    (hψ : Nonempty (Gr (IsLocalRing.maximalIdeal R) ≃+* vero n d k)) :
    Nonempty (AdicCompletion (IsLocalRing.maximalIdeal R) R ≃+* AdicCompletion (vJ n d k) (vero n d k)) := by
  obtain ⟨ψ⟩ := hψ
  have hI : IsLocalRing.maximalIdeal R ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hres : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ IsLocalRing.maximalIdeal R := by
    intro r
    obtain ⟨c, hc⟩ := hs (IsLocalRing.residue R r)
    refine ⟨c, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← hc, sub_eq_zero]
    exact IsScalarTower.algebraMap_apply k R (IsLocalRing.ResidueField R) c
  obtain ⟨ψ', h⟩ := normalise ψ hd hI (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) hres
  exact final (toGr (toRData ψ' hd hI hres h)) hd

end OMA.Aux275215

theorem OMA.solution : type_of% @OMA.S_mo_275215.main := by
  intro k _ _ n d hd R _ _ _ _ _ _ hs _ hψ
  have : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing k R
  have h := OMA.Aux275215.solve k n d hd R hs hψ
  rw [← OMA.Aux275215.vJ_eq hd] at h
  exact h
