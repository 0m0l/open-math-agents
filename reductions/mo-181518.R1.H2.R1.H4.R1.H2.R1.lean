import OMAReductions.R_mo_181518_R1_H2_R1_H4_R1

open MvPolynomial Finset Function Equiv Matrix

namespace OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → ∀ k : Fin (b + 3), ∀ (𝔪 : Ideal (MvPolynomial (Fin (b + 2)) ℂ)) [𝔪.IsMaximal],
  let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ; let A := MvPolynomial (Fin m) ℂ
  let L := Localization 𝔪.primeCompl
  let σ : R →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ A L).comp (aeval (k.insertNth (α := fun _ => A) 1 X))
  let W : Matrix (Fin (K + 1)) (Fin (K + b + 1)) L := fun v e => let q := e.1 + 1 - v.1
    if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then σ (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0
  let pV : Matrix Unit (Fin (K + 1)) L := fun _ v => σ (((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1)
  ∃ (pE : Matrix (Fin (b + 1)) (Fin (K + b + 1)) L) (iE : Matrix (Fin (K + b + 1)) (Fin (b + 1)) L)
    (iV : Matrix (Fin (K + 1)) Unit L) (H : Matrix (Fin (K + b + 1)) (Fin (K + 1)) L)
    (eC : Fin (b + 1) ⊕ Fin K ≃ Fin (K + b + 1)) (r₀ : Fin (K + 1)),
    pV * W = 0 ∧ W * iE = 0 ∧ pE * iE = 1 ∧ pV * iV = 1 ∧ H * W + iE * pE = 1 ∧ W * H + iV * pV = 1 ∧
    IsUnit (W.submatrix r₀.succAbove (eC ∘ .inr)).det

def H2 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → let m := b+2; let K := m*a; let R := MvPolynomial (Fin (m+1)) ℂ
  let F := Fin (b+1); let E := Fin (K+b+1); let V := Fin (K+1); let I := F → E ⊕ V; let Q := Matrix
  let lc (f : I) := #{t | (f t).isLeft}
  let W : Q V E R := fun v e => let q := e.1+1-v.1
    if h : v.1 ≤ e.1+1 ∧ q ≤ m then ((m*v.1 : R) - K*q) * (X ⟨q, by omega⟩ : R) else 0
  let M : Q I I R := fun f f' => ∑ t, match f t, f' t with
  | .inr v, .inl e => if f' = update f t (.inl e) then (-1) ^ #{s | s < t ∧ (f s).isLeft} * W v e else 0 | _, _ => 0
  let c0 (v : V) := ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1
  let P {T : Type} [CommRing T] (u : I → T) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
  let S {T} [CommRing T] (p : ℤ) := if -(b+1 : ℤ) ≤ p ∧ p ≤ 0 then {u : I → T | (∀ f, lc f ≠ b+1-(-p).toNat → u f = 0) ∧ P u} else {0}
  let J {T} [CommRing T] (c : V → T) (q : ℤ) := {α : Q I I T | (∀ f' f, (lc f' : ℤ) ≠ lc f - q → α f' f = 0) ∧ (∀ f, P (α · f)) ∧ (∀ f', P (α f')) ∧ ∀ f g, ∑ v, c v * α (Fin.cons (.inr v) g) f = 0}
  let d {T} [CommRing T] (N : Q I I T) (q : ℤ) α := N * α - (-1 : T) ^ q.natAbs • (α * N)
  ∃ Φ : ℤ → (I → R) →ₗ[R] Q I I R, (∀ p f f' g, (Φ p (Pi.single f 1) f' g).IsHomogeneous ((b+1)*a)) ∧
  (∀ p u, u ∈ S p → Φ p u ∈ J c0 p ∧ d M p (Φ p u) = Φ (p+1) (Mᵀ *ᵥ u)) ∧
  ∀ (L : Type) [CommRing L] [Algebra ℂ L] (σ : R →ₐ[ℂ] L) (pE : Q F E L) (iE : Q E F L) (iV : Q V Unit L) (H : Q E V L) (e : F ⊕ Fin K ≃ E) (r : V),
  let Z := W.map σ; let N := M.map σ; let c := σ ∘ c0; let v : Q Unit V L := fun _ => c
  let G q (u : I → L) := ∑ f, u f • (Φ q (Pi.single f 1)).map σ
  v*Z=0 → Z*iE=0 → pE*iE=1 → v*iV=1 → H*Z+iE*pE=1 → Z*H+iV*v=1 → IsUnit (Z.submatrix r.succAbove (e ∘ .inr)).det →
  ∀ p ≤ -2, (∀ u ∈ S (p+1), ∀ β ∈ J c p, Nᵀ*ᵥu=0 → G (p+1) u = d N p β → ∃ w ∈ S p, u = Nᵀ*ᵥw) ∧
  (∀ γ ∈ J c (p+1), d N (p+1) γ = 0 → ∃ u ∈ S (p+1), ∃ β ∈ J c p, Nᵀ*ᵥu=0 ∧ γ = G (p+1) u + d N p β)

lemma loc_clear_fin {A : Type} [CommRing A] {ι : Type} [Fintype ι]
    (𝔪 : Ideal A) [𝔪.IsPrime] (v : ι → Localization 𝔪.primeCompl) :
    ∃ s : 𝔪.primeCompl, ∃ w : ι → A, ∀ i, algebraMap A (Localization 𝔪.primeCompl) (w i) = algebraMap A (Localization 𝔪.primeCompl) s.1 * v i := by
  classical
  have h1 : ∀ i : ι, ∃ p : A × 𝔪.primeCompl, v i = IsLocalization.mk' (Localization 𝔪.primeCompl) p.1 p.2 := fun i => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl (v i)
    exact ⟨(a, s), h.symm⟩
  let aOf : ι → A := fun i => (Classical.choose (h1 i)).1
  let sOf : ι → 𝔪.primeCompl := fun i => (Classical.choose (h1 i)).2
  have hspec : ∀ i, v i = IsLocalization.mk' (Localization 𝔪.primeCompl) (aOf i) (sOf i) :=
    fun i => Classical.choose_spec (h1 i)
  let s : 𝔪.primeCompl := ∏ j : ι, sOf j
  let w : ι → A := fun i => (∏ j ∈ Finset.univ.erase i, (sOf j).1) * aOf i
  refine ⟨s, w, fun i => ?_⟩
  rw [hspec i]
  have hs : s.1 = (∏ j ∈ Finset.univ.erase i, (sOf j).1) * (sOf i).1 := by
    have : s.1 = ∏ j : ι, (sOf j).1 := by simp [s]
    rw [this, ← Finset.prod_erase_mul Finset.univ (fun j => (sOf j).1) (Finset.mem_univ i)]
  dsimp only [w]
  rw [map_mul, hs, map_mul, mul_assoc, IsLocalization.mk'_spec' (Localization 𝔪.primeCompl)]

lemma loc_annih_fin {A : Type} [CommRing A] {ι : Type} [Fintype ι]
    (𝔪 : Ideal A) [𝔪.IsPrime] (e : ι → A) (h0 : ∀ i, algebraMap A (Localization 𝔪.primeCompl) (e i) = 0) :
    ∃ t : 𝔪.primeCompl, ∀ i, t.1 * e i = 0 := by
  classical
  have h1 : ∀ i : ι, ∃ t : 𝔪.primeCompl, t.1 * e i = 0 := fun i => by
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff 𝔪.primeCompl (Localization 𝔪.primeCompl) (e i)).mp (h0 i)
    exact ⟨t, by simpa [mul_comm] using ht⟩
  let tOf : ι → 𝔪.primeCompl := fun i => Classical.choose (h1 i)
  have htSpec : ∀ i, (tOf i).1 * e i = 0 := fun i => Classical.choose_spec (h1 i)
  refine ⟨∏ j : ι, tOf j, fun i => ?_⟩
  have ht : (∏ j : ι, tOf j : 𝔪.primeCompl).1 = (∏ j ∈ Finset.univ.erase i, (tOf j).1) * (tOf i).1 := by
    have h1 : (∏ j : ι, tOf j : 𝔪.primeCompl).1 = ∏ j : ι, (tOf j).1 := by simp
    rw [h1, ← Finset.prod_erase_mul Finset.univ (fun j => (tOf j).1) (Finset.mem_univ i)]
  rw [ht, mul_assoc, htSpec i, mul_zero]

lemma qis_of_localized_mat
    {A : Type} [CommRing A] (b K : ℕ) (targetLeft : ℤ → ℕ)
    (MA DA : Matrix (Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)) (Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)) A)
    (cA : Fin (K + 1) → A)
    (Φ0 : ℤ → (Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)) →
      Matrix (Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)) (Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)) A)
    (hloc : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal],
      let L := Localization 𝔪.primeCompl
      let ι : A →+* L := algebraMap A L
      let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
      let ML : Matrix I I L := MA.map ι
      let DL : Matrix I I L := DA.map ι
      let cL : Fin (K + 1) → L := ι ∘ cA
      let ΦL : ℤ → (I → L) → Matrix I I L := fun q u => ∑ f, u f • (Φ0 q f).map ι
      let P (u : I → L) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
      let SL (p : ℤ) : Set (I → L) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ targetLeft p → u f = 0) ∧ P u} else {0}
      let HL (q : ℤ) : Set (Matrix I I L) := {α | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - q → α f' f = 0) ∧
        (∀ f, P (α · f)) ∧ (∀ f', P (α f')) ∧ ∀ f g, ∑ v, cL v * α (Fin.cons (.inr v) g) f = 0}
      let dH (q : ℤ) (α : Matrix I I L) := ML * α - (-1 : L) ^ q.natAbs • (α * ML)
      ∀ p ≤ -2,
        (∀ u β, u ∈ SL (p + 1) → β ∈ HL p → DL *ᵥ u = 0 → ΦL (p + 1) u = dH p β → ∃ w ∈ SL p, u = DL *ᵥ w) ∧
        (∀ γ ∈ HL (p + 1), dH (p + 1) γ = 0 → ∃ u ∈ SL (p + 1), ∃ β ∈ HL p, DL *ᵥ u = 0 ∧ γ = ΦL (p + 1) u + dH p β)) :
    let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
    let ΦA : ℤ → (I → A) → Matrix I I A := fun q u => ∑ f, u f • Φ0 q f
    let P (u : I → A) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
    let SA (p : ℤ) : Set (I → A) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ targetLeft p → u f = 0) ∧ P u} else {0}
    let HA (q : ℤ) : Set (Matrix I I A) := {α | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - q → α f' f = 0) ∧
      (∀ f, P (α · f)) ∧ (∀ f', P (α f')) ∧ ∀ f g, ∑ v, cA v * α (Fin.cons (.inr v) g) f = 0}
    let dA (q : ℤ) (α : Matrix I I A) := MA * α - (-1 : A) ^ q.natAbs • (α * MA)
    ∀ p ≤ -2,
      (∀ u β, u ∈ SA (p + 1) → β ∈ HA p → DA *ᵥ u = 0 → ΦA (p + 1) u = dA p β → ∃ w ∈ SA p, u = DA *ᵥ w) ∧
      (∀ γ ∈ HA (p + 1), dA (p + 1) γ = 0 → ∃ u ∈ SA (p + 1), ∃ β ∈ HA p, DA *ᵥ u = 0 ∧ γ = ΦA (p + 1) u + dA p β) := by
  classical
  dsimp only
  let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
  let ΦA : ℤ → (I → A) → Matrix I I A := fun q u => ∑ f, u f • Φ0 q f
  let PA (u : I → A) := ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f
  let SA (p : ℤ) : Set (I → A) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ targetLeft p → u f = 0) ∧ PA u} else {0}
  let HA (q : ℤ) : Set (Matrix I I A) := {α | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - q → α f' f = 0) ∧
    (∀ f, PA (α · f)) ∧ (∀ f', PA (α f')) ∧ ∀ f g, ∑ v, cA v * α (Fin.cons (.inr v) g) f = 0}
  let dA (q : ℤ) (α : Matrix I I A) := MA * α - (-1 : A) ^ q.natAbs • (α * MA)
  have hSA_zero : ∀ q, (0 : I → A) ∈ SA q := fun q => by
    dsimp only [SA]; split_ifs
    · exact ⟨fun _ _ => rfl, fun _ _ => by split_ifs <;> simp⟩
    · rfl
  have hSA_add : ∀ q u₁ u₂, u₁ ∈ SA q → u₂ ∈ SA q → u₁ + u₂ ∈ SA q := fun q u₁ u₂ hu₁ hu₂ => by
    dsimp only [SA] at hu₁ hu₂ ⊢; split_ifs at hu₁ hu₂ ⊢
    · refine ⟨fun f hf => by simp [hu₁.1 f hf, hu₂.1 f hf], fun f s => ?_⟩
      simp only [Pi.add_apply, hu₁.2 f s, hu₂.2 f s]; split_ifs <;> ring
    · rw [Set.mem_singleton_iff] at hu₁ hu₂ ⊢; rw [hu₁, hu₂, add_zero]
  have hSA_smul : ∀ q (r : A) u, u ∈ SA q → r • u ∈ SA q := fun q r u hu => by
    dsimp only [SA] at hu ⊢; split_ifs at hu ⊢
    · refine ⟨fun f hf => by simp [hu.1 f hf], fun f s => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hu.2 f s]; split_ifs <;> ring
    · rw [Set.mem_singleton_iff] at hu ⊢; rw [hu, smul_zero]
  have hHA_zero : ∀ q, (0 : Matrix I I A) ∈ HA q := fun q =>
    ⟨fun _ _ _ => rfl, fun _ _ _ => by split_ifs <;> simp, fun _ _ _ => by split_ifs <;> simp, fun _ _ => by simp⟩
  have hHA_add : ∀ q α₁ α₂, α₁ ∈ HA q → α₂ ∈ HA q → α₁ + α₂ ∈ HA q := fun q α₁ α₂ hα₁ hα₂ =>
    ⟨fun f' f h => by simp [hα₁.1 f' f h, hα₂.1 f' f h],
     fun f f' s => by simp only [Matrix.add_apply, hα₁.2.1 f f' s, hα₂.2.1 f f' s]; split_ifs <;> ring,
     fun f' f s => by simp only [Matrix.add_apply, hα₁.2.2.1 f' f s, hα₂.2.2.1 f' f s]; split_ifs <;> ring,
     fun f g => by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, hα₁.2.2.2 f g, hα₂.2.2.2 f g, add_zero]⟩
  have hHA_smul : ∀ q (r : A) α, α ∈ HA q → r • α ∈ HA q := fun q r α hα =>
    ⟨fun f' f h => by simp [hα.1 f' f h],
     fun f f' s => by simp only [Matrix.smul_apply, smul_eq_mul, hα.2.1 f f' s]; split_ifs <;> ring,
     fun f' f s => by simp only [Matrix.smul_apply, smul_eq_mul, hα.2.2.1 f' f s]; split_ifs <;> ring,
     fun f g => by
       calc ∑ v, cA v * (r • α) (Fin.cons (.inr v) g) f
           = r * ∑ v, cA v * α (Fin.cons (.inr v) g) f := by
             rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp [smul_eq_mul]; ring
         _ = 0 := by rw [hα.2.2.2 f g, mul_zero]⟩
  have hΦA_add : ∀ q u₁ u₂, ΦA q (u₁ + u₂) = ΦA q u₁ + ΦA q u₂ := fun q u₁ u₂ => by
    dsimp only [ΦA]; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hΦA_smul : ∀ q (r : A) u, ΦA q (r • u) = r • ΦA q u := fun q r u => by
    dsimp only [ΦA]; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hdA_add : ∀ q α₁ α₂, dA q (α₁ + α₂) = dA q α₁ + dA q α₂ := fun q α₁ α₂ => by
    dsimp only [dA]; rw [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
  have hdA_smul : ∀ q (r : A) α, dA q (r • α) = r • dA q α := fun q r α => by
    dsimp only [dA]; rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ r, smul_sub]
  intro p hp
  constructor
  · intro u β hu hβ hDu hΦu
    let J : Ideal A :=
      { carrier := {s : A | ∃ w ∈ SA p, s • u = DA *ᵥ w}
        add_mem' := fun {s₁ s₂} ⟨w₁, hw₁, he₁⟩ ⟨w₂, hw₂, he₂⟩ =>
          ⟨w₁ + w₂, hSA_add p w₁ w₂ hw₁ hw₂, by rw [add_smul, he₁, he₂, Matrix.mulVec_add]⟩
        zero_mem' := ⟨0, hSA_zero p, by simp⟩
        smul_mem' := fun r {s} ⟨w, hw, he⟩ =>
          ⟨r • w, hSA_smul p r w hw, by rw [smul_eq_mul, mul_smul, he, Matrix.mulVec_smul]⟩ }
    have hJ_top : J = ⊤ := by
      by_contra hne
      obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal J hne
      let L := Localization 𝔪.primeCompl
      let ι : A →+* L := algebraMap A L
      let ML : Matrix I I L := MA.map ι
      let DL : Matrix I I L := DA.map ι
      let cL : Fin (K + 1) → L := ι ∘ cA
      let ΦL : ℤ → (I → L) → Matrix I I L := fun q v => ∑ f, v f • (Φ0 q f).map ι
      let dL (q : ℤ) (α : Matrix I I L) := ML * α - (-1 : L) ^ q.natAbs • (α * ML)
      have hDm : ∀ v : I → A, DL *ᵥ (ι ∘ v) = ι ∘ (DA *ᵥ v) := fun v => by
        funext f'; change ∑ f, ι (DA f' f) * ι (v f) = ι (∑ f, DA f' f * v f)
        rw [map_sum]; refine Finset.sum_congr rfl fun f _ => (map_mul ι _ _).symm
      have hdLm : ∀ q (α : Matrix I I A), dL q (α.map ι) = (dA q α).map ι := fun q α => by
        ext f' f
        simp only [dL, dA, ML, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          map_sub, map_mul, map_pow, map_neg, map_one, Matrix.mul_apply, map_sum]
      have hΦm : ∀ q (v : I → A), ΦL q (ι ∘ v) = (ΦA q v).map ι := fun q v => by
        ext f' f
        simp only [ΦL, ΦA, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          map_sum, map_mul, Function.comp_apply]
      have huL : (ι ∘ u) ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {v : I → L | (∀ f, #{t | (f t).isLeft} ≠ targetLeft (p + 1) → v f = 0) ∧
          ∀ f (s : Fin b), v (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -v f else v f} else {0}) := by
        split_ifs at hu ⊢
        · refine ⟨fun f hf => by simp [Function.comp_apply, hu.1 f hf], fun f s => ?_⟩
          simp only [Function.comp_apply, hu.2 f s]; split_ifs <;> simp
        · rw [Set.mem_singleton_iff] at hu ⊢; funext f; simp [hu]
      have hβL : β.map ι ∈ {α : Matrix I I L | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - p → α f' f = 0) ∧
          (∀ f f' (s : Fin b), α (f' ∘ swap s.castSucc s.succ) f = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
          (∀ f' f (s : Fin b), α f' (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
          ∀ f g, ∑ v, cL v * α (Fin.cons (.inr v) g) f = 0} :=
        ⟨fun f' f h => by simp [Matrix.map_apply, hβ.1 f' f h],
         fun f f' s => by simp only [Matrix.map_apply, hβ.2.1 f f' s]; split_ifs <;> simp,
         fun f' f s => by simp only [Matrix.map_apply, hβ.2.2.1 f' f s]; split_ifs <;> simp,
         fun f g => by
           have := congrArg ι (hβ.2.2.2 f g)
           simpa [map_sum, map_mul, cL, Function.comp_apply] using this⟩
      have hDuL : DL *ᵥ (ι ∘ u) = 0 := by rw [hDm u, hDu]; funext f; exact map_zero ι
      have hΦuL : ΦL (p + 1) (ι ∘ u) = dL p (β.map ι) :=
        (hΦm (p + 1) u).trans ((congrArg (Matrix.map · ι) hΦu).trans (hdLm p β).symm)
      obtain ⟨wL, hwL, hu_eq⟩ := (hloc 𝔪 p hp).1 (ι ∘ u) (β.map ι) huL hβL hDuL hΦuL
      dsimp only at hwL
      obtain ⟨s, w₀, hw₀⟩ := loc_clear_fin 𝔪 wL
      let errType := (I ⊕ (I × Fin b)) ⊕ I
      let err : errType → A := fun x => match x with
        | .inl (.inl f) => if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then (if #{t | (f t).isLeft} ≠ targetLeft p then w₀ f else 0) else w₀ f
        | .inl (.inr (f, s')) => w₀ (f ∘ swap s'.castSucc s'.succ) -
            (if (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft then -w₀ f else w₀ f)
        | .inr f => s.1 * u f - (DA *ᵥ w₀) f
      have herr0 : ∀ x, ι (err x) = 0 := fun x => by
        cases x with
        | inl x =>
          cases x with
          | inl f =>
            dsimp only [err]
            split_ifs with hrg hne
            · rw [if_pos hrg] at hwL; rw [hw₀ f, hwL.1 f hne, mul_zero]
            · exact map_zero ι
            · rw [if_neg hrg, Set.mem_singleton_iff] at hwL; rw [hw₀ f, hwL, Pi.zero_apply, mul_zero]
          | inr fs =>
            rcases fs with ⟨f, s'⟩
            dsimp only [err]; rw [map_sub]
            by_cases hrg : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0
            · rw [if_pos hrg] at hwL
              have hs' : wL (f ∘ swap s'.castSucc s'.succ) =
                  if (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft then -wL f else wL f := hwL.2 f s'
              rw [hw₀]
              by_cases hb : (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft
              · rw [if_pos hb, map_neg, hw₀ f]; rw [if_pos hb] at hs'; rw [hs']; ring
              · rw [if_neg hb, hw₀ f]; rw [if_neg hb] at hs'; rw [hs']; ring
            · rw [if_neg hrg, Set.mem_singleton_iff] at hwL
              have h1 : ι (w₀ (f ∘ swap s'.castSucc s'.succ)) = 0 := by rw [hw₀, hwL, Pi.zero_apply, mul_zero]
              have h2 : ι (w₀ f) = 0 := by rw [hw₀, hwL, Pi.zero_apply, mul_zero]
              rw [h1, zero_sub]
              split_ifs
              · rw [map_neg, h2, neg_zero, neg_zero]
              · rw [h2, neg_zero]
        | inr f =>
          dsimp only [err]; rw [map_sub, map_mul]
          have hDw : ι ((DA *ᵥ w₀) f) = ι s.1 * (DL *ᵥ wL) f := by
            have h1 : (DL *ᵥ (ι ∘ w₀)) f = ι ((DA *ᵥ w₀) f) := congrFun (hDm w₀) f
            rw [← h1]
            change ∑ g, DL f g * ι (w₀ g) = ι s.1 * ∑ g, DL f g * wL g
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by rw [hw₀ g]; ring
          rw [hDw, ← hu_eq]; dsimp only [Function.comp_apply]; ring
      obtain ⟨t, ht⟩ := loc_annih_fin 𝔪 err herr0
      have hts_mem : (t * s).1 ∈ J := by
        refine ⟨t.1 • w₀, ?_, ?_⟩
        · dsimp only [SA]; split_ifs with hrg
          · refine ⟨fun f hf => ?_, fun f s' => ?_⟩
            · have h0 := ht (.inl (.inl f)); simp only [err, if_pos hrg, if_pos hf] at h0
              simpa [Pi.smul_apply, smul_eq_mul] using h0
            · have h0 := ht (.inl (.inr (f, s'))); simp only [err] at h0
              simp only [Pi.smul_apply, smul_eq_mul]; split_ifs at h0 ⊢ <;> linear_combination h0
          · rw [Set.mem_singleton_iff]; funext f
            have h0 := ht (.inl (.inl f)); simp only [err, if_neg hrg] at h0
            simpa [Pi.smul_apply, smul_eq_mul] using h0
        · funext f
          have h0 := ht (.inr f); simp only [err] at h0
          change (t.1 * s.1) * u f = (DA *ᵥ (t.1 • w₀)) f
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; linear_combination h0
      exact (t * s).2 (hle hts_mem)
    have h1J : (1 : A) ∈ J := hJ_top.symm ▸ Submodule.mem_top
    rcases h1J with ⟨w, hw, he⟩
    rw [one_smul] at he
    exact ⟨w, hw, he⟩
  · intro γ hγ hdγ
    let J : Ideal A :=
      { carrier := {s : A | ∃ u ∈ SA (p + 1), ∃ β ∈ HA p, DA *ᵥ u = 0 ∧ s • γ = ΦA (p + 1) u + dA p β}
        add_mem' := fun {s₁ s₂} ⟨u₁, hu₁, β₁, hβ₁, hDu₁, he₁⟩ ⟨u₂, hu₂, β₂, hβ₂, hDu₂, he₂⟩ =>
          ⟨u₁ + u₂, hSA_add (p + 1) u₁ u₂ hu₁ hu₂, β₁ + β₂, hHA_add p β₁ β₂ hβ₁ hβ₂,
            by rw [Matrix.mulVec_add, hDu₁, hDu₂, add_zero],
            by rw [add_smul, he₁, he₂, hΦA_add, hdA_add]; abel⟩
        zero_mem' := ⟨0, hSA_zero (p + 1), 0, hHA_zero p, by simp, by simp [ΦA, dA]⟩
        smul_mem' := fun r {s} ⟨u, hu, β, hβ, hDu, he⟩ =>
          ⟨r • u, hSA_smul (p + 1) r u hu, r • β, hHA_smul p r β hβ,
            by rw [Matrix.mulVec_smul, hDu, smul_zero],
            by rw [smul_eq_mul, mul_smul, he, smul_add, hΦA_smul, hdA_smul]⟩ }
    have hJ_top : J = ⊤ := by
      by_contra hne
      obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal J hne
      let L := Localization 𝔪.primeCompl
      let ι : A →+* L := algebraMap A L
      let ML : Matrix I I L := MA.map ι
      let DL : Matrix I I L := DA.map ι
      let cL : Fin (K + 1) → L := ι ∘ cA
      let ΦL : ℤ → (I → L) → Matrix I I L := fun q v => ∑ f, v f • (Φ0 q f).map ι
      let dL (q : ℤ) (α : Matrix I I L) := ML * α - (-1 : L) ^ q.natAbs • (α * ML)
      have hDm : ∀ v : I → A, DL *ᵥ (ι ∘ v) = ι ∘ (DA *ᵥ v) := fun v => by
        funext f'; change ∑ f, ι (DA f' f) * ι (v f) = ι (∑ f, DA f' f * v f)
        rw [map_sum]; refine Finset.sum_congr rfl fun f _ => (map_mul ι _ _).symm
      have hdLm : ∀ q (α : Matrix I I A), dL q (α.map ι) = (dA q α).map ι := fun q α => by
        ext f' f
        simp only [dL, dA, ML, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          map_sub, map_mul, map_pow, map_neg, map_one, Matrix.mul_apply, map_sum]
      have hΦm : ∀ q (v : I → A), ΦL q (ι ∘ v) = (ΦA q v).map ι := fun q v => by
        ext f' f
        simp only [ΦL, ΦA, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          map_sum, map_mul, Function.comp_apply]
      have hγL : γ.map ι ∈ {α : Matrix I I L | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - (p + 1) → α f' f = 0) ∧
          (∀ f f' (s : Fin b), α (f' ∘ swap s.castSucc s.succ) f = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
          (∀ f' f (s : Fin b), α f' (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
          ∀ f g, ∑ v, cL v * α (Fin.cons (.inr v) g) f = 0} :=
        ⟨fun f' f h => by simp [Matrix.map_apply, hγ.1 f' f h],
         fun f f' s => by simp only [Matrix.map_apply, hγ.2.1 f f' s]; split_ifs <;> simp,
         fun f' f s => by simp only [Matrix.map_apply, hγ.2.2.1 f' f s]; split_ifs <;> simp,
         fun f g => by
           have := congrArg ι (hγ.2.2.2 f g)
           simpa [map_sum, map_mul, cL, Function.comp_apply] using this⟩
      have hdγL : dL (p + 1) (γ.map ι) = 0 := by
        rw [hdLm (p + 1) γ, show dA (p + 1) γ = 0 from hdγ]; ext f' f; exact map_zero ι
      obtain ⟨uL, huL, βL, hβL, hDuL, hγ_eq⟩ := (hloc 𝔪 p hp).2 (γ.map ι) hγL hdγL
      dsimp only at huL hβL hγ_eq
      obtain ⟨s, uv₀, huv₀⟩ := loc_clear_fin 𝔪 (Sum.elim uL (fun x : I × I => βL x.1 x.2))
      let u₀ : I → A := fun f => uv₀ (.inl f)
      let β₀ : Matrix I I A := Matrix.of fun f' f => uv₀ (.inr (f', f))
      have hu₀ : ∀ f, ι (u₀ f) = ι s.1 * uL f := fun f => huv₀ (.inl f)
      have hβ₀ : ∀ f' f, ι (β₀ f' f) = ι s.1 * βL f' f := fun f' f => huv₀ (.inr (f', f))
      let errType := ((I ⊕ (I × Fin b)) ⊕ ((I × I) ⊕ ((I × I × Fin b) ⊕ (I × I × Fin b) ⊕ (I × (Fin b → Fin (K + b + 1) ⊕ Fin (K + 1)))))) ⊕ (I ⊕ (I × I))
      let err : errType → A := fun x => match x with
        | .inl (.inl (.inl f)) => if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then (if #{t | (f t).isLeft} ≠ targetLeft (p + 1) then u₀ f else 0) else u₀ f
        | .inl (.inl (.inr (f, s'))) => u₀ (f ∘ swap s'.castSucc s'.succ) -
            (if (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft then -u₀ f else u₀ f)
        | .inl (.inr (.inl (f', f))) => if (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - p then β₀ f' f else 0
        | .inl (.inr (.inr (.inl (f, f', s')))) => β₀ (f' ∘ swap s'.castSucc s'.succ) f -
            (if (f' s'.castSucc).isLeft ∧ (f' s'.succ).isLeft then -β₀ f' f else β₀ f' f)
        | .inl (.inr (.inr (.inr (.inl (f', f, s'))))) => β₀ f' (f ∘ swap s'.castSucc s'.succ) -
            (if (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft then -β₀ f' f else β₀ f' f)
        | .inl (.inr (.inr (.inr (.inr (f, g))))) => ∑ v, cA v * β₀ (Fin.cons (.inr v) g) f
        | .inr (.inl f) => (DA *ᵥ u₀) f
        | .inr (.inr (f', f)) => s.1 * γ f' f - (ΦA (p + 1) u₀ + dA p β₀) f' f
      have herr0 : ∀ x, ι (err x) = 0 := fun x => by
        rcases x with (⟨f | ⟨f, s'⟩⟩ | ⟨⟨f', f⟩ | ⟨⟨f, f', s'⟩ | ⟨⟨f', f, s'⟩ | ⟨f, g⟩⟩⟩⟩) | (f | ⟨f', f⟩)
        · dsimp only [err]
          split_ifs with hrg hne
          · rw [if_pos hrg] at huL; rw [hu₀ f, huL.1 f hne, mul_zero]
          · exact map_zero ι
          · rw [if_neg hrg, Set.mem_singleton_iff] at huL; rw [hu₀ f, huL, Pi.zero_apply, mul_zero]
        · dsimp only [err]; rw [map_sub]
          by_cases hrg : -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0
          · rw [if_pos hrg] at huL
            have hs' : uL (f ∘ swap s'.castSucc s'.succ) =
                if (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft then -uL f else uL f := huL.2 f s'
            rw [hu₀]
            by_cases hb : (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft
            · rw [if_pos hb, map_neg, hu₀ f]; rw [if_pos hb] at hs'; rw [hs']; ring
            · rw [if_neg hb, hu₀ f]; rw [if_neg hb] at hs'; rw [hs']; ring
          · rw [if_neg hrg, Set.mem_singleton_iff] at huL
            have h1 : ι (u₀ (f ∘ swap s'.castSucc s'.succ)) = 0 := by rw [hu₀, huL, Pi.zero_apply, mul_zero]
            have h2 : ι (u₀ f) = 0 := by rw [hu₀, huL, Pi.zero_apply, mul_zero]
            rw [h1, zero_sub]
            split_ifs
            · rw [map_neg, h2, neg_zero, neg_zero]
            · rw [h2, neg_zero]
        · dsimp only [err]; split_ifs with hne
          · rw [hβ₀ f' f, hβL.1 f' f hne, mul_zero]
          · exact map_zero ι
        · dsimp only [err]; rw [map_sub, hβ₀]
          have hs' : βL (f' ∘ swap s'.castSucc s'.succ) f =
              if (f' s'.castSucc).isLeft ∧ (f' s'.succ).isLeft then -βL f' f else βL f' f := hβL.2.1 f f' s'
          by_cases hb : (f' s'.castSucc).isLeft ∧ (f' s'.succ).isLeft
          · rw [if_pos hb, map_neg, hβ₀]; rw [if_pos hb] at hs'; rw [hs']; ring
          · rw [if_neg hb, hβ₀]; rw [if_neg hb] at hs'; rw [hs']; ring
        · dsimp only [err]; rw [map_sub, hβ₀]
          have hs' : βL f' (f ∘ swap s'.castSucc s'.succ) =
              if (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft then -βL f' f else βL f' f := hβL.2.2.1 f' f s'
          by_cases hb : (f s'.castSucc).isLeft ∧ (f s'.succ).isLeft
          · rw [if_pos hb, map_neg, hβ₀]; rw [if_pos hb] at hs'; rw [hs']; ring
          · rw [if_neg hb, hβ₀]; rw [if_neg hb] at hs'; rw [hs']; ring
        · dsimp only [err]; rw [map_sum]
          calc ∑ v, ι (cA v * β₀ (Fin.cons (.inr v) g) f)
              = ι s.1 * ∑ v, cL v * βL (Fin.cons (.inr v) g) f := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
                rw [map_mul, hβ₀]; dsimp only [cL, Function.comp_apply]; ring
            _ = 0 := by rw [hβL.2.2.2 f g, mul_zero]
        · dsimp only [err]
          have h1 : (DL *ᵥ (ι ∘ u₀)) f = ι ((DA *ᵥ u₀) f) := congrFun (hDm u₀) f
          rw [← h1]
          calc (DL *ᵥ (ι ∘ u₀)) f
              = ι s.1 * (DL *ᵥ uL) f := by
                change ∑ g, DL f g * ι (u₀ g) = ι s.1 * ∑ g, DL f g * uL g
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by rw [hu₀ g]; ring
            _ = 0 := by rw [hDuL, Pi.zero_apply, mul_zero]
        · dsimp only [err]; rw [map_sub, map_mul, Matrix.add_apply, map_add]
          have hΦ0 : ι (ΦA (p + 1) u₀ f' f) = ι s.1 * ΦL (p + 1) uL f' f := by
            have h1 : ΦL (p + 1) (ι ∘ u₀) f' f = ι (ΦA (p + 1) u₀ f' f) :=
              congrFun (congrFun (hΦm (p + 1) u₀) f') f
            rw [← h1]
            simp only [ΦL, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => by rw [hu₀ g]; ring
          have hd0 : ι (dA p β₀ f' f) = ι s.1 * dL p βL f' f := by
            have h1 : dL p (β₀.map ι) f' f = ι (dA p β₀ f' f) :=
              congrFun (congrFun (hdLm p β₀) f') f
            rw [← h1]
            have hβmap : β₀.map ι = ι s.1 • βL := by ext r c; exact hβ₀ r c
            rw [hβmap]
            simp only [dL, Matrix.mul_smul, Matrix.smul_mul, smul_comm _ (ι s.1), ← smul_sub,
              Matrix.smul_apply, smul_eq_mul]
          rw [hΦ0, hd0, ← mul_add]
          have hγf := congrFun (congrFun hγ_eq f') f
          change ι s.1 * (γ.map ι) f' f - ι s.1 * _ = 0
          rw [hγf]
          change ι s.1 * (ΦL (p + 1) uL f' f + dL p βL f' f) - ι s.1 * (ΦL (p + 1) uL f' f + dL p βL f' f) = 0
          ring
      obtain ⟨t, ht⟩ := loc_annih_fin 𝔪 err herr0
      have hts_mem : (t * s).1 ∈ J := by
        refine ⟨t.1 • u₀, ?_, t.1 • β₀, ?_, ?_, ?_⟩
        · dsimp only [SA]; split_ifs with hrg
          · refine ⟨fun f hf => ?_, fun f s' => ?_⟩
            · have h0 := ht (.inl (.inl (.inl f))); simp only [err, if_pos hrg, if_pos hf] at h0
              simpa [Pi.smul_apply, smul_eq_mul] using h0
            · have h0 := ht (.inl (.inl (.inr (f, s')))); simp only [err] at h0
              simp only [Pi.smul_apply, smul_eq_mul]; split_ifs at h0 ⊢ <;> linear_combination h0
          · rw [Set.mem_singleton_iff]; funext f
            have h0 := ht (.inl (.inl (.inl f))); simp only [err, if_neg hrg] at h0
            simpa [Pi.smul_apply, smul_eq_mul] using h0
        · refine ⟨fun f' f hne => ?_, fun f f' s' => ?_, fun f' f s' => ?_, fun f g => ?_⟩
          · have h0 := ht (.inl (.inr (.inl (f', f)))); simp only [err, if_pos hne] at h0
            simpa [Matrix.smul_apply, smul_eq_mul] using h0
          · have h0 := ht (.inl (.inr (.inr (.inl (f, f', s'))))); simp only [err] at h0
            simp only [Matrix.smul_apply, smul_eq_mul]; split_ifs at h0 ⊢ <;> linear_combination h0
          · have h0 := ht (.inl (.inr (.inr (.inr (.inl (f', f, s')))))); simp only [err] at h0
            simp only [Matrix.smul_apply, smul_eq_mul]; split_ifs at h0 ⊢ <;> linear_combination h0
          · have h0 := ht (.inl (.inr (.inr (.inr (.inr (f, g)))))); simp only [err] at h0
            calc ∑ v, cA v * (t.1 • β₀) (Fin.cons (.inr v) g) f
                = t.1 * ∑ v, cA v * β₀ (Fin.cons (.inr v) g) f := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp [smul_eq_mul]; ring
              _ = 0 := h0
        · funext f
          have h0 := ht (.inr (.inl f)); simp only [err] at h0
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; exact h0
        · ext f' f
          have h0 := ht (.inr (.inr (f', f))); simp only [err] at h0
          rw [hΦA_smul, hdA_smul, ← smul_add]
          change (t.1 * s.1) * γ f' f = t.1 * (ΦA (p + 1) u₀ + dA p β₀) f' f
          linear_combination h0
      exact (t * s).2 (hle hts_mem)
    have h1J : (1 : A) ∈ J := hJ_top.symm ▸ Submodule.mem_top
    rcases h1J with ⟨u, hu, β, hβ, hDu, he⟩
    rw [one_smul] at he
    exact ⟨u, hu, β, hβ, hDu, he⟩

theorem main : H1 → H2 → OMA.R_mo_181518_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 a b ha
  dsimp only
  let m := b + 2
  let K := m * a
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let A := MvPolynomial (Fin m) ℂ
  let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
  let W : Matrix (Fin (K + 1)) (Fin (K + b + 1)) R := fun v e => let q := e.1 + 1 - v.1
    if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R) else 0
  let M_R : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
    | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
      (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
  obtain ⟨Φ, hΦ_hom, hΦ_ch, hΦ_qis⟩ := h2 a b ha
  refine ⟨Φ, hΦ_hom, ?_, ?_⟩
  · intro p u hu
    have hch := hΦ_ch p u hu
    have hch_congr : ∀ (M₁ M₂ : Matrix I I R), M₁ = M₂ →
        (M₁ * Φ p u - (-1 : R) ^ p.natAbs • (Φ p u * M₁) = Φ (p + 1) (M₁ᵀ *ᵥ u)) →
        (M₂ * Φ p u - (-1 : R) ^ p.natAbs • (Φ p u * M₂) = Φ (p + 1) (mulVecLin M₂ᵀ u)) := by
      intro M₁ M₂ h; subst h; intro hh; exact hh
    refine ⟨hch.1, hch_congr _ M_R ?_ hch.2⟩
    refine Matrix.ext fun f f' => Finset.sum_congr rfl fun t _ => ?_
    cases f t <;> cases f' t <;> try rfl
    rename_i v e; dsimp only
    by_cases h1 : f' = update f t (.inl e)
    · by_cases h2 : v.1 ≤ e.1 + 1 ∧ e.1 + 1 - v.1 ≤ m
      · rw [if_pos h1, dif_pos h2, dif_pos ⟨h1, h2⟩]
      · rw [if_pos h1, dif_neg h2, mul_zero, dif_neg (fun h => h2 ⟨h.2.1, h.2.2⟩)]
    · rw [if_neg h1, dif_neg (fun h => h1 h.1)]
  · intro k
    let ρ : R →ₐ[ℂ] A := aeval (k.insertNth (α := fun _ => A) 1 X)
    let MA : Matrix I I A := M_R.map ρ
    let cR : Fin (K + 1) → R := fun v => ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1
    let cA : Fin (K + 1) → A := ρ ∘ cR
    let Φ0 : ℤ → I → Matrix I I A := fun q f => (Φ q (Pi.single f 1)).map ρ
    refine qis_of_localized_mat (A := MvPolynomial (Fin m) ℂ) b K (fun p => b + 1 - (-p).toNat) MA MAᵀ cA Φ0 ?_
    intro 𝔪 hmax
    let L := Localization 𝔪.primeCompl
    let ι : A →+* L := algebraMap A L
    let σ : R →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ A L).comp ρ
    obtain ⟨pE, iE, iV, H, eC, r₀, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := h1 a b ha k 𝔪
    have hW_map : (fun (v : Fin (K + 1)) (e : Fin (K + b + 1)) => let q := e.1 + 1 - v.1
        if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then σ (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0) = W.map σ := by
      refine Matrix.ext fun v e => ?_
      rw [Matrix.map_apply]; dsimp only [W]; split_ifs with h
      · rfl
      · exact (map_zero σ).symm
    rw [hW_map] at hp1 hp2 hp5 hp6 hp7
    have hq := hΦ_qis L σ pE iE iV H eC r₀ hp1 hp2 hp3 hp4 hp5 hp6 hp7
    have hQis_congr : ∀ (M₁ : Matrix I I R), M₁ = M_R →
        (∀ p ≤ -2,
          (∀ u ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-(p + 1)).toNat → u f = 0) ∧
            ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
            ∀ β ∈ {α : Matrix I I L | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - p → α f' f = 0) ∧
              (∀ f f' (s : Fin b), α (f' ∘ swap s.castSucc s.succ) f = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
              (∀ f' f (s : Fin b), α f' (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
              ∀ f g, ∑ v, (σ ∘ cR) v * α (Fin.cons (.inr v) g) f = 0},
            (M₁.map σ)ᵀ *ᵥ u = 0 →
            (∑ f, u f • (Φ (p + 1) (Pi.single f 1)).map σ) = (M₁.map σ) * β - (-1 : L) ^ p.natAbs • (β * (M₁.map σ)) →
            ∃ w ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-p).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
              u = (M₁.map σ)ᵀ *ᵥ w) ∧
          (∀ γ ∈ {α : Matrix I I L | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - (p + 1) → α f' f = 0) ∧
              (∀ f f' (s : Fin b), α (f' ∘ swap s.castSucc s.succ) f = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
              (∀ f' f (s : Fin b), α f' (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
              ∀ f g, ∑ v, (σ ∘ cR) v * α (Fin.cons (.inr v) g) f = 0},
            (M₁.map σ) * γ - (-1 : L) ^ (p + 1).natAbs • (γ * (M₁.map σ)) = 0 →
            ∃ u ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-(p + 1)).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
            ∃ β ∈ {α : Matrix I I L | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - p → α f' f = 0) ∧
              (∀ f f' (s : Fin b), α (f' ∘ swap s.castSucc s.succ) f = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
              (∀ f' f (s : Fin b), α f' (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
              ∀ f g, ∑ v, (σ ∘ cR) v * α (Fin.cons (.inr v) g) f = 0},
            (M₁.map σ)ᵀ *ᵥ u = 0 ∧ γ = (∑ f, u f • (Φ (p + 1) (Pi.single f 1)).map σ) + ((M₁.map σ) * β - (-1 : L) ^ p.natAbs • (β * (M₁.map σ))))) →
        (∀ p ≤ -2,
          (∀ u β, u ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-(p + 1)).toNat → u f = 0) ∧
            ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}) →
            β ∈ {α : Matrix I I L | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - p → α f' f = 0) ∧
              (∀ f f' (s : Fin b), α (f' ∘ swap s.castSucc s.succ) f = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
              (∀ f' f (s : Fin b), α f' (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
              ∀ f g, ∑ v, (ι ∘ cA) v * α (Fin.cons (.inr v) g) f = 0} →
            (MAᵀ.map ι) *ᵥ u = 0 →
            (∑ f, u f • (Φ0 (p + 1) f).map ι) = (MA.map ι) * β - (-1 : L) ^ p.natAbs • (β * (MA.map ι)) →
            ∃ w ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-p).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
              u = (MAᵀ.map ι) *ᵥ w) ∧
          (∀ γ ∈ {α : Matrix I I L | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - (p + 1) → α f' f = 0) ∧
              (∀ f f' (s : Fin b), α (f' ∘ swap s.castSucc s.succ) f = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
              (∀ f' f (s : Fin b), α f' (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
              ∀ f g, ∑ v, (ι ∘ cA) v * α (Fin.cons (.inr v) g) f = 0},
            (MA.map ι) * γ - (-1 : L) ^ (p + 1).natAbs • (γ * (MA.map ι)) = 0 →
            ∃ u ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-(p + 1)).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
            ∃ β ∈ {α : Matrix I I L | (∀ f' f, (#{t | (f' t).isLeft} : ℤ) ≠ #{t | (f t).isLeft} - p → α f' f = 0) ∧
              (∀ f f' (s : Fin b), α (f' ∘ swap s.castSucc s.succ) f = if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
              (∀ f' f (s : Fin b), α f' (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
              ∀ f g, ∑ v, (ι ∘ cA) v * α (Fin.cons (.inr v) g) f = 0},
            (MAᵀ.map ι) *ᵥ u = 0 ∧ γ = (∑ f, u f • (Φ0 (p + 1) f).map ι) + ((MA.map ι) * β - (-1 : L) ^ p.natAbs • (β * (MA.map ι))))) := by
      intro M₁ hM₁ hqN; subst hM₁
      exact fun p hp => ⟨fun u β hu hβ => (hqN p hp).1 u hu β hβ, (hqN p hp).2⟩
    refine hQis_congr _ ?_ hq
    refine Matrix.ext fun f f' => Finset.sum_congr rfl fun t _ => ?_
    cases f t <;> cases f' t <;> try rfl
    rename_i v e; dsimp only
    by_cases h1 : f' = update f t (.inl e)
    · by_cases h2 : v.1 ≤ e.1 + 1 ∧ e.1 + 1 - v.1 ≤ m
      · rw [if_pos h1, dif_pos h2, dif_pos ⟨h1, h2⟩]
      · rw [if_pos h1, dif_neg h2, mul_zero, dif_neg (fun h => h2 ⟨h.2.1, h.2.2⟩)]
    · rw [if_neg h1, dif_neg (fun h => h1 h.1)]

end OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1
