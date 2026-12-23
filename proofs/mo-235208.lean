import OMAStatements.S_mo_235208

namespace Sol

open OMA.S_mo_235208

section Alg

variable {K V : Type} {R : CommRingData K}

theorem add_zero' (M : ModData R V) (x : V) : M.add x M.zero = x := by
  rw [M.add_comm]
  exact M.zero_add x

theorem eq_zero_of_add_self (M : ModData R V) (x : V) (h : M.add x x = x) : x = M.zero := by
  have h1 : M.add (M.add x x) (M.neg x) = M.add x (M.neg x) := by rw [h]
  rw [M.add_assoc, M.add_neg, add_zero'] at h1
  exact h1

theorem neg_unique (M : ModData R V) (a b : V) (h : M.add a b = M.zero) : a = M.neg b := by
  have h1 : M.add (M.add a b) (M.neg b) = M.add M.zero (M.neg b) := by rw [h]
  rw [M.add_assoc, M.add_neg, add_zero', M.zero_add] at h1
  exact h1

theorem neg_neg' (M : ModData R V) (x : V) : M.neg (M.neg x) = x :=
  (neg_unique M x (M.neg x) (M.add_neg x)).symm

theorem smul_zero' (M : ModData R V) (c : K) : M.smul c M.zero = M.zero := by
  apply eq_zero_of_add_self M
  rw [← M.smul_add, M.zero_add]

theorem zero_smul' (M : ModData R V) (x : V) : M.smul R.zero x = M.zero := by
  apply eq_zero_of_add_self M
  rw [← M.add_smul, R.zero_add]

theorem neg_smul' (M : ModData R V) (c : K) (x : V) :
    M.smul (R.neg c) x = M.neg (M.smul c x) := by
  apply neg_unique M
  rw [← M.add_smul, R.add_comm, R.add_neg, zero_smul']

theorem ring_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm]
  exact R.zero_add a

theorem ring_neg_neg (a : K) : R.neg (R.neg a) = a := by
  have h : R.add (R.add (R.neg (R.neg a)) (R.neg a)) a = R.add R.zero a := by
    rw [R.add_comm (R.neg (R.neg a)) (R.neg a), R.add_neg]
  rw [R.add_assoc, R.add_comm (R.neg a) a, R.add_neg, ring_add_zero, R.zero_add] at h
  exact h

theorem linop_zero {M : ModData R V} (D : LinOp M) : D.apply M.zero = M.zero := by
  apply eq_zero_of_add_self M
  rw [← D.map_add, M.zero_add]

end Alg

theorem part1a {K V W : Type} {R : CommRingData K} {M : ModData R V} {N : ModData R W}
    (D₁ : LinOp M) (D₂ : LinOp N) (U : GaugeEquiv D₁ D₂) (lam : K) :
    (∀ v, Eigenspace D₁ lam v ↔ Eigenspace D₂ lam (U.toFun v)) ∧
      (IsEigenvalue D₁ lam ↔ IsEigenvalue D₂ lam) := by
  have hz : U.toFun M.zero = N.zero := by
    apply eq_zero_of_add_self N
    rw [← U.map_add, M.zero_add]
  have key : ∀ v, Eigenspace D₁ lam v ↔ Eigenspace D₂ lam (U.toFun v) := by
    intro v
    unfold Eigenspace
    constructor
    · intro h
      rw [← U.intertwine, h, U.map_smul]
    · intro h
      have h2 : U.toFun (D₁.apply v) = U.toFun (M.smul lam v) := by
        rw [U.intertwine, h, U.map_smul]
      have h3 := congrArg U.invFun h2
      rw [U.left_inv, U.left_inv] at h3
      exact h3
  refine ⟨key, ?_, ?_⟩
  · rintro ⟨v, hv, he⟩
    refine ⟨U.toFun v, ?_, (key v).1 he⟩
    intro h0
    apply hv
    have h1 := congrArg U.invFun h0
    rw [U.left_inv, ← hz, U.left_inv] at h1
    exact h1
  · rintro ⟨w, hw, he⟩
    refine ⟨U.invFun w, ?_, ?_⟩
    · intro h0
      apply hw
      rw [← U.right_inv w, h0, hz]
    · apply (key _).2
      rw [U.right_inv]
      exact he

theorem part1b {K V : Type} {R : CommRingData K} {M : ModData R V}
    (D : LinOp M) (J : ChargeConj D) (lam : K) :
    (∀ v, Eigenspace D lam v → Eigenspace D (J.σ lam) (J.toFun v)) ∧
      (J.σ lam = lam → IsEigenvalue D lam →
        ∃ v, v ≠ M.zero ∧ Eigenspace D lam (J.toFun v)) := by
  have key : ∀ v, Eigenspace D lam v → Eigenspace D (J.σ lam) (J.toFun v) := by
    intro v h
    unfold Eigenspace at *
    rw [← J.comm, h, J.map_smul]
  refine ⟨key, ?_⟩
  rintro hs ⟨v, hv, he⟩
  refine ⟨v, hv, ?_⟩
  have h1 := key v he
  rw [hs] at h1
  exact h1

theorem chiral_eig {K V : Type} {R : CommRingData K} {M : ModData R V}
    (D : LinOp M) (Γ : ChiralityOp D) (lam : K) (v : V) (he : Eigenspace D lam v) :
    Eigenspace D (R.neg lam) (Γ.toFun v) := by
  unfold Eigenspace at *
  have h1 := Γ.anticomm v
  rw [he, Γ.map_smul] at h1
  rw [neg_smul' M, h1, neg_neg' M]

theorem chiral_step {K V : Type} {R : CommRingData K} {M : ModData R V}
    (D : LinOp M) (Γ : ChiralityOp D) (lam : K) :
    IsEigenvalue D lam → IsEigenvalue D (R.neg lam) := by
  have hz : Γ.toFun M.zero = M.zero := by
    apply eq_zero_of_add_self M
    rw [← Γ.map_add, M.zero_add]
  rintro ⟨v, hv, he⟩
  refine ⟨Γ.toFun v, ?_, chiral_eig D Γ lam v he⟩
  intro h0
  apply hv
  have h1 := congrArg Γ.invFun h0
  rw [Γ.left_inv, ← hz, Γ.left_inv] at h1
  exact h1

theorem part1c {K V : Type} {R : CommRingData K} {M : ModData R V}
    (D : LinOp M) (Γ : ChiralityOp D) (lam : K) :
    IsEigenvalue D lam ↔ IsEigenvalue D (R.neg lam) := by
  constructor
  · exact chiral_step D Γ lam
  · intro h
    have h1 := chiral_step D Γ _ h
    rw [ring_neg_neg] at h1
    exact h1

theorem part1d {K V : Type} {R : CommRingData K} {M : ModData R V}
    (D : LinOp M) (c mu : K) :
    IsEigenvalue (shiftOp D c) mu ↔ IsEigenvalue D (R.add mu (R.neg c)) := by
  have key : ∀ v, Eigenspace (shiftOp D c) mu v ↔ Eigenspace D (R.add mu (R.neg c)) v := by
    intro v
    unfold Eigenspace
    show M.add (D.apply v) (M.smul c v) = M.smul mu v ↔
      D.apply v = M.smul (R.add mu (R.neg c)) v
    rw [M.add_smul, neg_smul' M]
    constructor
    · intro h
      rw [← h, M.add_assoc, M.add_neg, add_zero']
    · intro h
      rw [h, M.add_assoc, M.add_comm (M.neg (M.smul c v)) (M.smul c v), M.add_neg, add_zero']
  unfold IsEigenvalue
  exact exists_congr fun v => and_congr_right fun _ => key v

theorem part2a {K V₁ V₂ : Type} {R : CommRingData K} {M₁ : ModData R V₁} {M₂ : ModData R V₂}
    (D₁ : LinOp M₁) (D₂ : LinOp M₂) (lam : K) :
    IsEigenvalue (dirSumOp D₁ D₂) lam ↔ IsEigenvalue D₁ lam ∨ IsEigenvalue D₂ lam := by
  constructor
  · rintro ⟨⟨v1, v2⟩, hv, he⟩
    have he0 : (D₁.apply v1, D₂.apply v2) = (M₁.smul lam v1, M₂.smul lam v2) := he
    have he' := Prod.mk.inj he0
    by_cases h1 : v1 = M₁.zero
    · right
      refine ⟨v2, ?_, he'.2⟩
      intro h2
      apply hv
      show (v1, v2) = (M₁.zero, M₂.zero)
      rw [h1, h2]
    · left
      exact ⟨v1, h1, he'.1⟩
  · rintro (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · refine ⟨(v, M₂.zero), ?_, ?_⟩
      · intro h
        apply hv
        exact congrArg Prod.fst h
      · unfold Eigenspace at he
        show (D₁.apply v, D₂.apply M₂.zero) = (M₁.smul lam v, M₂.smul lam M₂.zero)
        rw [he, linop_zero, smul_zero']
    · refine ⟨(M₁.zero, v), ?_, ?_⟩
      · intro h
        apply hv
        exact congrArg Prod.snd h
      · unfold Eigenspace at he
        show (D₁.apply M₁.zero, D₂.apply v) = (M₁.smul lam M₁.zero, M₂.smul lam v)
        rw [he, linop_zero, smul_zero']

theorem coord_eig {K V : Type} {R : CommRingData K} {M : ModData R V} {r : Nat}
    (D : LinOp M) (lam : K) (k : Fin r) (v : V) (he : Eigenspace D lam v) :
    Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v) := by
  unfold Eigenspace at *
  funext j
  show D.apply (if j = k then v else M.zero) = M.smul lam (if j = k then v else M.zero)
  by_cases h : j = k
  · rw [if_pos h]
    exact he
  · rw [if_neg h, linop_zero, smul_zero']

theorem coord_ne {K V : Type} {R : CommRingData K} {M : ModData R V} {r : Nat}
    (k : Fin r) (v : V) (hv : v ≠ M.zero) :
    coordEmbed (M := M) k v ≠ (finPowMod r M).zero := by
  intro h
  apply hv
  have h1 := congrFun h k
  have h2 : (if k = k then v else M.zero) = M.zero := h1
  rw [if_pos rfl] at h2
  exact h2

theorem part2b {K V : Type} {R : CommRingData K} {M : ModData R V}
    (r : Nat) (hr : 0 < r) (D : LinOp M) (lam : K) :
    (IsEigenvalue (trivialTwistOp r D) lam ↔ IsEigenvalue D lam) ∧
      (∀ v, v ≠ M.zero → Eigenspace D lam v →
        (∀ k : Fin r, coordEmbed (M := M) k v ≠ (finPowMod r M).zero ∧
          Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v)) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ →
          coordEmbed (M := M) k₁ v ≠ coordEmbed (M := M) k₂ v)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨f, hf, he⟩
    have he0 : (trivialTwistOp r D).apply f = (finPowMod r M).smul lam f := he
    have hex : ∃ i, f i ≠ M.zero := by
      apply Classical.byContradiction
      intro hcon
      apply hf
      funext i
      apply Classical.byContradiction
      intro hi
      exact hcon ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have h1 := congrFun he0 i
    exact ⟨f i, hi, h1⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨coordEmbed (M := M) ⟨0, hr⟩ v, coord_ne _ v hv, coord_eig D lam _ v he⟩
  · intro v hv he
    refine ⟨fun k => ⟨coord_ne k v hv, coord_eig D lam k v he⟩, ?_⟩
    intro k₁ k₂ hk h
    apply hv
    have h0 := congrFun h k₁
    have h3 : (if k₁ = k₁ then v else M.zero) = (if k₁ = k₂ then v else M.zero) := h0
    rw [if_pos rfl, if_neg hk] at h3
    exact h3

theorem part2c {K V : Type} {R : CommRingData K} {M : ModData R V}
    (D B : LinOp M) (lam mu : K) (v : V) :
    Eigenspace D lam v → Eigenspace B mu v →
      Eigenspace (addOp D B) (R.add lam mu) v := by
  intro h1 h2
  unfold Eigenspace at *
  show M.add (D.apply v) (B.apply v) = M.smul (R.add lam mu) v
  rw [h1, h2, M.add_smul]

theorem circle_eig (s lam : Int) :
    IsEigenvalue (circleDirac s) lam ↔ ∃ n : Int, lam = 2 * n + s := by
  constructor
  · rintro ⟨f, hf, he⟩
    have he0 : (circleDirac s).apply f = seqMod.smul lam f := he
    have hex : ∃ n, f n ≠ 0 := by
      apply Classical.byContradiction
      intro hcon
      apply hf
      funext n
      apply Classical.byContradiction
      intro hn
      exact hcon ⟨n, hn⟩
    obtain ⟨n, hn⟩ := hex
    have h1 := congrFun he0 n
    have h2 : (2 * n + s) * f n = lam * f n := h1
    exact ⟨n, (Int.eq_of_mul_eq_mul_right hn h2).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨fun m => if m = n then 1 else 0, ?_, ?_⟩
    · intro h
      have h1 := congrFun h n
      have h2 : (if n = n then (1 : Int) else 0) = 0 := h1
      rw [if_pos rfl] at h2
      omega
    · unfold Eigenspace
      funext m
      show (2 * m + s) * (if m = n then (1 : Int) else 0) =
        (2 * n + s) * (if m = n then (1 : Int) else 0)
      by_cases hm : m = n
      · rw [hm]
      · rw [if_neg hm, Int.mul_zero, Int.mul_zero]

theorem part3b :
    IsEigenvalue (circleDirac 0) 0 ∧
      ¬ IsEigenvalue (circleDirac 1) 0 ∧
      ∀ lam : Int, ¬ (IsEigenvalue (circleDirac 0) lam ∧ IsEigenvalue (circleDirac 1) lam) := by
  refine ⟨(circle_eig 0 0).2 ⟨0, by omega⟩, fun h => ?_, fun lam h => ?_⟩
  · obtain ⟨n, hn⟩ := (circle_eig 1 0).1 h
    omega
  · obtain ⟨n, hn⟩ := (circle_eig 0 lam).1 h.1
    obtain ⟨m, hm⟩ := (circle_eig 1 lam).1 h.2
    omega

theorem part3c (s k lam : Int) :
    (IsEigenvalue (circleDirac (s + 2 * k)) lam ↔ IsEigenvalue (circleDirac s) lam) ∧
      (∀ v, Eigenspace (circleDirac (s + 2 * k)) lam v ↔
        Eigenspace (circleDirac s) lam ((circleLargeGauge s k).toFun v)) ∧
      ¬ (IsEigenvalue (circleDirac s) lam ∧ IsEigenvalue (circleDirac (s + 1)) lam) := by
  refine ⟨(part1a _ _ (circleLargeGauge s k) lam).2,
    (part1a _ _ (circleLargeGauge s k) lam).1, ?_⟩
  rintro ⟨h1, h2⟩
  obtain ⟨n, hn⟩ := (circle_eig s lam).1 h1
  obtain ⟨m, hm⟩ := (circle_eig (s + 1) lam).1 h2
  omega

theorem part4 :
    (∀ lam : Int, IsEigenvalue (dirSumOp (circleDirac 0) (circleDirac 1)) lam) ∧
      ¬ IsEigenvalue (trivialTwistOp 2 (circleDirac 0)) 1 ∧
      IsEigenvalue (trivialTwistOp 2 (circleDirac 0)) 0 ∧
      (∀ lam : Int,
        (IsEigenvalue (circleDirac 0) lam ↔ IsEigenvalue (circleDirac 0) (-lam)) ∧
        (∀ v, Eigenspace (circleDirac 0) lam v →
          Eigenspace (circleDirac 0) (-lam) (circleChirality.toFun v))) := by
  refine ⟨fun lam => ?_, fun h => ?_, ?_, fun lam => ⟨?_, fun v hv => ?_⟩⟩
  · apply (part2a (circleDirac 0) (circleDirac 1) lam).2
    by_cases h : lam % 2 = 0
    · exact Or.inl ((circle_eig 0 lam).2 ⟨lam / 2, by omega⟩)
    · exact Or.inr ((circle_eig 1 lam).2 ⟨lam / 2, by omega⟩)
  · obtain ⟨n, hn⟩ := (circle_eig 0 1).1 ((part2b 2 (by omega) (circleDirac 0) 1).1.1 h)
    omega
  · exact (part2b 2 (by omega) (circleDirac 0) 0).1.2 ((circle_eig 0 0).2 ⟨0, by omega⟩)
  · rw [circle_eig, circle_eig]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨-n, by omega⟩
    · rintro ⟨n, hn⟩
      exact ⟨-n, by omega⟩
  · exact chiral_eig (circleDirac 0) circleChirality lam v hv

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_235208.main := by
  exact ⟨Sol.part1a, Sol.part1b, Sol.part1c, Sol.part1d, Sol.part2a, Sol.part2b, Sol.part2c,
    Sol.circle_eig, Sol.part3b, Sol.part3c, Sol.part4⟩
