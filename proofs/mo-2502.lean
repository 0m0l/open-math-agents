import OMAStatements.S_mo_2502
namespace OMA.S_mo_2502
noncomputable section
abbrev z6 (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev z33 (n : ℕ) := z6 n ≃ₐ[ℂ] z6 n
abbrev G := FreeSolvable 2 3
abbrev H : Type := ↥(derivedSeries G 1)
abbrev z2 (r : ℕ) := Multiplicative (Fin r → ℤ)
abbrev z1 (d : ℕ) := MvPolynomial (Fin d) ℚ
def z228 {n : ℕ} (f : G →* z33 n) : H →* z33 n :=
  f.comp (derivedSeries G 1).subtype
def z93 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n)) : Prop :=
  ∀ g : H, ∀ x ∈ v, ρ g x ∈ Subring.closure (v : Set (z6 n))
def z227 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n)) : Prop :=
  ∀ a b : H, (∀ x ∈ v, ρ a x = ρ b x) → a = b
def Fits {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n))
    (S : Set H) (m : ℕ) : Prop :=
  ∃ W : Submodule ℚ (↥v → z6 n), Module.Finite ℚ W ∧
    Module.finrank ℚ W ≤ m ∧ ∀ g ∈ S, (fun x : ↥v => ρ g x.val) ∈ W
abbrev z11 := H →₀ ℝ
abbrev z53 (b : ℕ) := MultilinearMap ℝ (fun _ : Fin b => z11) ℝ
def z118 {b : ℕ} (D : z53 b) (x : Fin b → H) : ℝ :=
  D (fun i => Finsupp.single (x i) 1)
def z60 {b : ℕ} (D : z53 b) (g : H) : ℝ :=
  z118 D (fun i => if i.val = 0 then g else 1)
def z23 {b : ℕ} (D : z53 b) (i j : Fin b)
    (z : Fin b → z11) (x y : z11) : ℝ :=
  D (Function.update (Function.update z i x) j y)
structure z32 {b : ℕ} (D : z53 b) : Prop where
  positive : ∀ x, 0 < z118 D x
  normalized : z118 D (fun _ => 1) = 1
  symmetric : ∀ (σ : Equiv.Perm (Fin b)) (x : Fin b → H), z118 D (x ∘ σ) = z118 D x
  invariant : ∀ (g : H) (x : Fin b → H), z118 D (fun i => g * x i) = z118 D x
  comparable : ∀ g h : H, ∃ c : ℝ, 0 < c ∧
    ∀ (i : Fin b) (x : Fin b → H),
      z118 D (Function.update x i g) ≤ c * z118 D (Function.update x i h)
  indexBound : ∀ (i j : Fin b), i ≠ j → ∀ z : Fin b → z11,
    (∀ k g, 0 ≤ z k g) → ∀ x y : z11,
    0 < z23 D i j z x x → z23 D i j z x y = 0 →
    z23 D i j z y y ≤ 0
abbrev z154 (K : Subgroup H) (t : ℕ) := Fin t → (Additive K →+ ℝ)
def z263 {K : Subgroup H} {t : ℕ} (θ : z154 K t)
    (letters : Finset K) (B : ℝ) (L : ℕ) (g : H) : Prop :=
  ∃ w : List K, w.length ≤ L ∧ (∀ x ∈ w, x ∈ letters) ∧ (w.prod : H) = g ∧
    ∀ u : List K, u <+: w → ∀ i, |θ i (Additive.ofMul u.prod)| ≤ B
def ball {r : ℕ} (ι : z2 r →* H) (l : ℕ) : Set H :=
  {g | ∃ a : z2 r, (∑ i, (a.toAdd i).natAbs) ≤ l ∧ ι a = g}
def z8 {r : ℕ} (i : Fin r) : z2 r :=
  Multiplicative.ofAdd (fun j => if j = i then 1 else 0)
def z259 {d r s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (u : Fin s → M) : Prop :=
  Submodule.span (z1 d) (Set.range u) = ⊤ ∧
  ∀ (i : Fin r) (a : z2 r), a = z8 i ∨ a = (z8 i)⁻¹ →
    ∀ j : Fin s, ∃ c : Fin s → z1 d,
      (∀ k, (c k).totalDegree ≤ 1) ∧ T a (u j) = ∑ k, c k • u k
def z232 {d r m : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] (T : z2 r →* (M ≃ₗ[z1 d] M))
    (u : z2 m →* z2 r) (bound : ℕ) : Prop :=
  ∃ (k : ℕ) (E : Fin k → IntermediateField ℚ (AlgebraicClosure ℚ)),
    (∀ i, Module.Finite ℚ (E i)) ∧ (∑ i, Module.finrank ℚ (E i)) ≤ bound ∧
    ∃ χ : ∀ i, z2 m →* (E i)ˣ,
      (∀ i, ∃ j : E i →ₗ[ℚ] M, Function.Injective j ∧
        ∀ (a : z2 m) (x : E i), T (u a) (j x) = j ((χ i a : E i) * x)) ∧
      (∀ a, (∀ i, χ i a = 1) → T (u a) = 1)
def z123 : Prop :=
  ∀ d : ℕ, ∃ C e : ℕ, ∀ (s r : ℕ) (M : Type) [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (v : Fin s → M),
    z259 T v → ∃ (m : ℕ) (u : z2 m →* z2 r),
      Function.Injective u ∧ r ≤ m + C * (s + 1) ^ e ∧
      z232 T u (C * (s + 1) ^ e)
theorem z357 {n : ℕ} (p : z6 n) :
    ∃ c : Finset ℂ, ∀ S : Subring (z6 n),
      (∀ i, MvPolynomial.X i ∈ S) →
      (∀ z ∈ c, MvPolynomial.C z ∈ S) → p ∈ S := by
  classical
  induction p using MvPolynomial.induction_on with
  | C z =>
    exact ⟨{z}, fun _ _ hc => hc z (Finset.mem_singleton_self _)⟩
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨d, hd⟩ := hq
    refine ⟨c ∪ d, fun S hx hz => S.add_mem (hc S hx ?_) (hd S hx ?_)⟩
    · exact fun z h => hz z (Finset.mem_union.mpr (Or.inl h))
    · exact fun z h => hz z (Finset.mem_union.mpr (Or.inr h))
  | mul_X p i hp =>
    obtain ⟨c, hc⟩ := hp
    exact ⟨c, fun S hx hz => S.mul_mem (hc S hx hz) (hx i)⟩
theorem z293 (n : ℕ) (f : G →* z33 n) (hf : Function.Injective f) :
    ∃ v : Finset (z6 n), z93 (z228 f) v ∧ z227 (z228 f) v := by
  classical
  let π : FreeGroup (Fin 2) →* G := QuotientGroup.mk' (derivedSeries (FreeGroup (Fin 2)) 3)
  let gen (i : Fin 2) (b : Bool) : G :=
    if b then π (FreeGroup.of i) else (π (FreeGroup.of i))⁻¹
  let p (t : Fin 2 × Bool × Fin n) : z6 n :=
    f (gen t.1 t.2.1) (MvPolynomial.X t.2.2)
  choose c hc using fun t => z357 (p t)
  let coeffs := Finset.univ.biUnion c
  let v : Finset (z6 n) :=
    (Finset.univ.image MvPolynomial.X) ∪ (coeffs.image MvPolynomial.C)
  let S := Subring.closure (v : Set (z6 n))
  have hx (i : Fin n) : MvPolynomial.X i ∈ v := by
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hs (x : z6 n) (h : x ∈ v) : x ∈ S := Subring.subset_closure h
  have hp (t : Fin 2 × Bool × Fin n) : p t ∈ S := by
    apply hc t S (fun i => hs _ (hx i))
    intro z hz
    have hz' : z ∈ coeffs := Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hz⟩
    exact hs _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨z, hz', rfl⟩)))
  let P (g : G) := ∀ x ∈ S, f g x ∈ S
  have hgen (i : Fin 2) (b : Bool) : P (gen i b) := by
    let e := f (gen i b)
    have hle : S ≤ S.comap e.toAlgHom.toRingHom := by
      apply Subring.closure_le.mpr
      intro x h
      change e x ∈ S
      rcases Finset.mem_union.mp (show x ∈ v from h) with h' | h'
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h'
        exact hp (i, b, j)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h'
        have he : e (MvPolynomial.C z) = MvPolynomial.C z := e.commutes z
        rw [he]
        exact hs _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨z, hz, rfl⟩)))
    exact fun _ h => hle h
  have hmul (a b : G) (ha : P a) (hb : P b) : P (a * b) := by
    intro x hx'
    rw [map_mul]
    exact ha _ (hb x hx')
  have hall (g : G) : P g := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries (FreeGroup (Fin 2)) 3) g
    change P (π w)
    induction w using FreeGroup.induction_on
    · rw [map_one]
      intro x h
      rw [map_one]
      exact h
    · rename_i i
      exact hgen i true
    · rename_i i _hi
      rw [map_inv]
      exact hgen i false
    · rename_i a b ha hb
      rw [map_mul]
      exact hmul _ _ ha hb
  refine ⟨v, fun g x h => hall g.val x (hs x h), ?_⟩
  intro a b hab
  apply Subtype.ext
  apply hf
  have he : (f a.val).toAlgHom = (f b.val).toAlgHom :=
    MvPolynomial.algHom_ext (fun i => hab _ (hx i))
  exact AlgEquiv.ext (fun x => congrArg (fun e : z6 n →ₐ[ℂ] z6 n => e x) he)
def z85 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n)) (J : Finset H) :
    Submodule ℚ (z6 n) :=
  Submodule.span ℚ (Set.range (fun t : ↥J × ↥v => ρ t.1.val t.2.val))
theorem z237 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n))
    (J : Finset H) : Module.Finite ℚ (z85 ρ v J) := by
  unfold z85
  exact Module.Finite.span_of_finite ℚ (Set.finite_range _)
theorem z297 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n))
    {J : Finset H} {g : H} (hg : g ∈ J) (x : ↥v) :
    ρ g x.val ∈ z85 ρ v J := by
  exact Submodule.subset_span ⟨(⟨g, hg⟩, x), rfl⟩
theorem z433 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n))
    {I J : Finset H} (h : I ⊆ J) : z85 ρ v I ≤ z85 ρ v J := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g, x⟩, rfl⟩
  exact z297 ρ v (h g.property) x
theorem z756 {n : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    {S : Set H} (U : Submodule ℚ (z6 n)) [Module.Finite ℚ U]
    (h : ∀ g ∈ S, ∀ x : ↥v, ρ g x.val ∈ U) :
    Fits ρ v S (v.card * Module.finrank ℚ U) := by
  classical
  let f : (↥v → U) →ₗ[ℚ] (↥v → z6 n) := LinearMap.compLeft U.subtype _
  refine ⟨LinearMap.range f, inferInstance, ?_, ?_⟩
  · calc
      _ ≤ Module.finrank ℚ (↥v → U) := LinearMap.finrank_range_le f
      _ = v.card * Module.finrank ℚ U := by simp [Module.finrank_pi_fintype]
  · exact fun g hg => ⟨fun x => ⟨ρ g x.val, h g hg x⟩, rfl⟩
theorem z615 {n : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    {S : Set H} {m : ℕ} (hs : 1 ∈ S)
    (h : ∀ J : Finset H, 1 ∈ J → ↑J ⊆ S → Module.finrank ℚ (z85 ρ v J) ≤ m) :
    Fits ρ v S (v.card * m) := by
  classical
  let d (J : Finset H) := Module.finrank ℚ (z85 ρ v J)
  let E := {k : ℕ | ∃ J : Finset H, 1 ∈ J ∧ ↑J ⊆ S ∧ d J = k}
  have hb : BddAbove E := by
    refine ⟨m, ?_⟩
    rintro _ ⟨J, hJ, hJS, rfl⟩
    exact h J hJ hJS
  have hn : E.Nonempty :=
    ⟨d {1}, {1}, Finset.mem_singleton_self _, by simpa using hs, rfl⟩
  obtain ⟨J, hJ, hJS, he⟩ := Nat.sSup_mem hn hb
  have := z237 ρ v J
  have hu (g : H) (hg : g ∈ S) (x : ↥v) : ρ g x.val ∈ z85 ρ v J := by
    have := z237 ρ v (insert g J)
    have he' : d (insert g J) ∈ E := by
      refine ⟨insert g J, Finset.mem_insert_of_mem hJ, ?_, rfl⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset hg hJS
    have heq : z85 ρ v J = z85 ρ v (insert g J) := by
      apply Submodule.eq_of_le_of_finrank_le (z433 ρ v (Finset.subset_insert _ _))
      exact (le_csSup hb he').trans he.ge
    rw [heq]
    exact z297 ρ v (Finset.mem_insert_self _ _) x
  obtain ⟨W, hw, hd, hg⟩ := z756 (z85 ρ v J) hu
  exact ⟨W, hw, hd.trans (Nat.mul_le_mul_left _ (h J hJ hJS)), hg⟩
def z207 : z53 1 :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ).compLinearMap
    (fun _ => Finsupp.linearCombination ℝ (fun _ : H => (1 : ℝ)))
theorem z86 (x : Fin 1 → H) : z118 z207 x = 1 := by
  simp [z118, z207]
theorem z321 : z32 z207 := by
  refine ⟨fun x => by simp [z86], z86 _, ?_, ?_, ?_, ?_⟩
  · intros
    simp only [z86]
  · intros
    simp only [z86]
  · exact fun _ _ => ⟨1, one_pos, fun _ _ => by simp [z86]⟩
  · exact fun i j h => False.elim (h (Subsingleton.elim i j))
theorem z732 (q : z11 → z11 → ℝ)
    (qa : ∀ u v w, q (u + v) w = q u w + q v w)
    (qm : ∀ (a : ℝ) u w, q (a • u) w = a * q u w)
    (qs : ∀ u v, q u v = q v u)
    (qp : ∀ u v, (∀ g, 0 ≤ u g) → (∀ g, 0 ≤ v g) → 0 ≤ q u v)
    (qf : ∀ u v, (∀ g, 0 ≤ u g) → (∀ g, 0 ≤ v g) →
      q u u * q v v ≤ q u v ^ 2)
    (x y : z11) (hx : 0 < q x x) (hxy : q x y = 0) : q y y ≤ 0 := by
  have qa' (u v w) : q u (v + w) = q u v + q u w := by
    rw [qs, qa, qs v, qs w]
  have qm' (a : ℝ) (u w) : q u (a • w) = a * q u w := by rw [qs, qm, qs w]
  let e := x.mapRange (fun r => |r|) (abs_zero) + y.mapRange (fun r => |r|) (abs_zero)
  have he (g) : e g = |x g| + |y g| := by simp [e]
  have he0 (g) : 0 ≤ e g := by rw [he]; positivity
  have hxp (g) : 0 ≤ (e + x) g := by
    rw [Finsupp.add_apply, he]
    linarith [neg_le_abs (x g), abs_nonneg (y g)]
  have hxm (g) : 0 ≤ (e + (-1 : ℝ) • x) g := by
    rw [Finsupp.add_apply, he, Finsupp.smul_apply, smul_eq_mul]
    linarith [le_abs_self (x g), abs_nonneg (y g)]
  have hq : 0 < q e e := by
    have h := qp _ _ hxp hxm
    simp only [qa, qa', qm', qs x e] at h
    linarith
  have ha : q e x ≠ 0 := by
    intro h
    have h' := qf _ _ he0 hxp
    simp only [qa, qa', qs x e, h] at h'
    nlinarith [mul_pos hq hx]
  let a := q e x
  let b := q e y
  let t := |b| + |a|
  let w := b • x + (-a) • y
  have horth : q e w = 0 := by
    unfold w a b
    rw [qa', qm', qm']
    ring
  have hp (g) : 0 ≤ (t • e + w) g := by
    simp only [w, t, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, he]
    have hb := neg_le_abs (b * x g)
    have hc := le_abs_self (a * y g)
    rw [abs_mul] at hb hc
    linarith [mul_nonneg (abs_nonneg b) (abs_nonneg (y g)),
      mul_nonneg (abs_nonneg a) (abs_nonneg (x g))]
  have hw : q w w ≤ 0 := by
    have h := qf _ _ he0 hp
    simp only [qa, qa', qm, qm', qs w e, horth] at h
    apply nonpos_of_mul_nonpos_right _ hq
    linarith
  have hww : q w w = b ^ 2 * q x x + a ^ 2 * q y y := by
    unfold w
    simp only [qa, qa', qm, qm', qs y x, hxy]
    ring
  rw [hww] at hw
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero (show a ≠ 0 from ha))
  linarith [mul_nonneg (sq_nonneg b) hx.le]
theorem z517 {b : ℕ} (_hb : 0 < b) (d : ℕ → ℝ)
    (hp : ∀ i, i ≤ b → 0 < d i)
    (hl : ∀ i, i + 2 ≤ b → d i * d (i + 2) ≤ d (i+1) ^ 2)
    (r : ℝ) (hr : 0 ≤ r) (h : d 1 ≤ d 0 * r) : d b ≤ d 0 * r ^ b := by
  have step (i : ℕ) (hi : i + 1 ≤ b) : d (i+1) ≤ d i * r := by
    induction i with
    | zero => exact h
    | succ i ih =>
      apply le_of_mul_le_mul_left _ (hp i (by omega))
      calc
        _ ≤ d (i+1) ^ 2 := hl i hi
        _ = d (i+1) * d (i+1) := sq _
        _ ≤ d (i+1) * (d i * r) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (hp (i+1) (by omega)).le
        _ = d i * (d (i+1) * r) := by ring
  suffices ∀ i, i ≤ b → d i ≤ d 0 * r ^ i from this b le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    exact (step i hi).trans (by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih (by omega)) hr)
theorem z522 (c t n : ℕ) (u : ℕ → ℕ)
    (hu : ∀ j, u j ≤ t - j*c) :
    2*c * (∑ j ∈ Finset.range n, u j) + (t + c - n*c) ^ 2 ≤ (t + c) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, show (n+1)*c = n*c+c from Nat.succ_mul n c]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    have h := hu n
    rw [show t + c - (n*c+c) = t - n*c by omega]
    by_cases ht : n*c ≤ t
    · rw [show t+c-n*c = t-n*c+c by omega]
      calc
        _ ≤ 2*c*(t-n*c) + (t-n*c)^2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
        _ = (t-n*c)^2 + 2*(t-n*c)*c := by ring
        _ ≤ _ := by rw [add_sq]; exact Nat.le_add_right _ _
    · rw [show t - n*c = 0 by omega, show u n = 0 by omega]
      simp
theorem z594 (a c d h e : ℕ)
    (est : ∀ m : ℕ, ∃ (n : ℕ) (u : ℕ → ℕ),
      d * m ^ 2 ≤ 2 * ∑ j ∈ Finset.range n, u j ∧
      ∀ j, u j ≤ (m+h)*a + e - j*c) : d*c ≤ a^2 := by
  let t := h*a + e + c
  let m := 2*a*t + t^2 + 1
  obtain ⟨n,u,hl,hu⟩ := est m
  have ht := z522 c ((m+h)*a+e) n u hu
  have hh : (d*c) * m^2 ≤ (m*a+t)^2 := by
    calc
      _ = c * (d*m^2) := by ring
      _ ≤ c * (2 * ∑ j ∈ Finset.range n, u j) := Nat.mul_le_mul_left _ hl
      _ = 2*c * (∑ j ∈ Finset.range n, u j) := by ring
      _ ≤ ((m+h)*a+e+c)^2 := le_trans (Nat.le_add_right _ _) ht
      _ = _ := by unfold t; ring
  by_contra! hbad
  have hm : 0 < m := Nat.succ_pos _
  have hsmall : (m*a+t)^2 < (a^2+1) * m^2 := by
    have h1 : t^2 ≤ t^2 * m := Nat.le_mul_of_pos_right _ hm
    have he : (2*a*t + t^2 + 1) * m = m^2 := by change m * m = m^2; ring
    nlinarith
  exact (not_le.mpr hsmall) ((Nat.mul_le_mul_right _ hbad).trans hh)
def z47 (r : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ e : ℕ, ∀ n, d*n ≤ r n + e ∧ r n ≤ d*n + e
theorem z440 (a c k j l p : ℕ) (A B : ℕ → ℕ)
    (ha : z47 A a) (hb : z47 B c)
    (hm : 0 < p → ∀ m : ℕ, m*p + B (j*m) ≤ A (k*m) + m*l) :
    p ≤ k*a + l - j*c := by
  by_cases hz : 0 < p
  · obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hb
    let m := r + s + 1
    have h : (p+j*c)*m ≤ (k*a+l)*m + (r+s) := by
      calc
        _ = m*p + c*(j*m) := by ring
        _ ≤ m*p + (B (j*m)+s) := Nat.add_le_add_left (hs _).1 _
        _ ≤ (a*(k*m)+r) + m*l + s := by
          have h1 := hm hz m
          have h2 := (hr (k*m)).2
          omega
        _ = _ := by ring
    by_contra! hbad
    have h' : k*a+l+1 ≤ p+j*c := by omega
    have hlt := Nat.mul_le_mul_right m h'
    rw [Nat.succ_mul] at hlt
    omega
  · omega
def z381 (d a c : ℕ) : Prop :=
  ∃ (A B : ℕ → ℕ) (W : ℕ → ℕ) (h l : ℕ),
    z47 A a ∧ z47 B c ∧
    (∀ m, d * m ^ 2 ≤ 2 * W (m+h)) ∧
    ∀ k, ∃ (n : ℕ) (u : ℕ → ℕ), W k = ∑ j ∈ Finset.range n, u j ∧
      ∀ j, 0 < u j → ∀ m, m*u j + B (j*m) ≤ A (k*m) + m*l
theorem z592 {d a c : ℕ} (hs : z381 d a c) : d*c ≤ a^2 := by
  obtain ⟨A, B, W, h, l, ha, hb, hl, hu⟩ := hs
  apply z594 a c d h l
  intro m
  obtain ⟨n, u, he, hp⟩ := hu (m+h)
  exact ⟨n, u, by simpa only [he] using hl m, fun j => z440 _ _ _ _ _ _ A B ha hb (hp j)⟩
def z316 (b : ℕ) (s : Finset H) : Finset (Fin b → H) := by
  classical
  exact Fintype.piFinset (fun _ : Fin b => s)
theorem z101 {b : ℕ} (s : Finset H) (x : Fin b → H) :
    x ∈ z316 b s ↔ ∀ i, x i ∈ s := by
  classical
  simp [z316]
def z96 {b : ℕ} (f : (Fin b → H) → ℝ) (z : Fin b → z11)
    (s : Finset H) : ℝ :=
  ∑ x ∈ z316 b s, (∏ i, z i (x i)) * f x
def z79 {b : ℕ} (z : Fin b → z11) : Finset H := by
  classical
  exact Finset.univ.biUnion (fun i => (z i).support)
theorem z110 {b : ℕ} (z : Fin b → z11) (i : Fin b) :
    (z i).support ⊆ z79 z := by
  classical
  exact fun _ h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
theorem z163 {b : ℕ} (f : (Fin b → H) → ℝ) (z : Fin b → z11)
    (s : Finset H) (hs : ∀ i, (z i).support ⊆ s) :
    z96 f z (z79 z) = z96 f z s := by
  classical
  apply Finset.sum_subset
  · intro x hx
    rw [z101] at hx ⊢
    intro i
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (hx i)
    exact hs k hk
  · intro x _ hx
    rw [z101] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have he : z i (x i) = 0 := by
      by_contra h
      exact hi (z110 z i (Finsupp.mem_support_iff.mpr h))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) he, zero_mul]
theorem z267 {b : ℕ} [DecidableEq (Fin b)] (z : Fin b → z11) (i : Fin b)
    (x : Fin b → H) (a : z11) :
    (∏ k, Function.update z i a k (x k)) =
      a (x i) * ∏ k ∈ Finset.univ.erase i, z k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1])
def z28 {b : ℕ} (f : (Fin b → H) → ℝ) : z53 b := by
  classical
  refine ⟨fun z => z96 f z (z79 z), ?_, ?_⟩
  · intro inst z i a c
    let s := z79 z ∪ a.support ∪ c.support
    have hs (w : z11) (hw : w.support ⊆ s) (k) :
        (Function.update z i w k).support ⊆ s := by
      by_cases h : k = i
      · simpa [h] using hw
      rw [Function.update_of_ne h]
      exact (z110 z k).trans
        (Finset.subset_union_left.trans Finset.subset_union_left)
    have ha : a.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
    have hc : c.support ⊆ s := Finset.subset_union_right
    have hac : (a+c).support ⊆ s := by
      intro g hg
      by_contra h
      have h1 : a g = 0 := Finsupp.notMem_support_iff.mp (fun hh => h (ha hh))
      have h2 : c g = 0 := Finsupp.notMem_support_iff.mp (fun hh => h (hc hh))
      exact Finsupp.mem_support_iff.mp hg (by simp [h1, h2])
    change z96 f _ _ = z96 f _ _ + z96 f _ _
    rw [z163 f _ s (hs _ hac), z163 f _ s (hs _ ha), z163 f _ s (hs _ hc)]
    simp only [z96, z267, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  · intro inst z i r a
    let s := z79 z ∪ a.support
    have hs (w : z11) (hw : w.support ⊆ a.support) (k) :
        (Function.update z i w k).support ⊆ s := by
      by_cases h : k = i
      · rw [h, Function.update_self]
        exact hw.trans Finset.subset_union_right
      rw [Function.update_of_ne h]
      exact (z110 z k).trans Finset.subset_union_left
    have hr : (r • a).support ⊆ a.support := by
      intro g hg
      by_contra hn
      have h0 := Finsupp.notMem_support_iff.mp hn
      exact Finsupp.mem_support_iff.mp hg (by simp [h0])
    change z96 f _ _ = r • z96 f _ _
    rw [z163 f _ s (hs _ hr), z163 f _ s (hs a (fun _ h => h))]
    simp only [z96, z267, Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem z188 {b : ℕ} (f : (Fin b → H) → ℝ) (x : Fin b → H) :
    z118 (z28 f) x = f x := by
  classical
  let z := fun i => Finsupp.single (x i) (1 : ℝ)
  change z96 f z (z79 z) = f x
  unfold z96
  rw [Finset.sum_eq_single x]
  · simp [z]
  · intro y _ h
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    have h0 : z k (y k) = 0 := Finsupp.single_eq_of_ne hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, zero_mul]
  · intro h
    exact False.elim (h ((z101 _ _).mpr (fun i =>
      z110 z i (Finsupp.mem_support_iff.mpr (by simp [z])))))
def z49 (x : H →₀ ℕ) : z11 :=
  x.mapRange (fun n : ℕ => (n : ℝ)) Nat.cast_zero
def z245 (x : z11) (n : ℕ) : H →₀ ℕ :=
  x.mapRange (fun r => ⌊((n : ℝ) + 1) * r⌋₊) (by simp)
def z133 (x : z11) (n : ℕ) : z11 :=
  ((n : ℝ) + 1)⁻¹ • z49 (z245 x n)
theorem z421 (x : z11) (n : ℕ) : (z133 x n).support ⊆ x.support := by
  intro g hg
  by_contra h
  have hz : x g = 0 := by simpa using h
  exact (Finsupp.mem_support_iff.mp hg) (by simp [z133, z49, z245, hz])
open Filter Topology in
theorem z307 (x : z11) (g : H) (hx : 0 ≤ x g) :
    Tendsto (fun n => z133 x n g) atTop (𝓝 (x g)) := by
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ => x g - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x g)) by
      simpa using (tendsto_const_nhds (x := x g)).sub hzero)
    tendsto_const_nhds
  · intro n
    have hp : 0 < (n : ℝ) + 1 := by positivity
    simp only [z133, Finsupp.smul_apply, smul_eq_mul, z49, z245,
      Finsupp.mapRange_apply, ← div_eq_inv_mul]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) * x g)]
  · intro n
    have hp : 0 < (n : ℝ) + 1 := by positivity
    simp only [z133, Finsupp.smul_apply, smul_eq_mul, z49, z245,
      Finsupp.mapRange_apply, ← div_eq_inv_mul]
    rw [div_le_iff₀ hp, mul_comm (x g)]
    exact Nat.floor_le (mul_nonneg hp.le hx)
open Filter Topology in
theorem z309 {b : ℕ} (f : (Fin b → H) → ℝ)
    (z : Fin b → z11) (hz : ∀ i g, 0 ≤ z i g) :
    Tendsto (fun n => z28 f (fun i => z133 (z i) n)) atTop (𝓝 (z28 f z)) := by
  have he (n : ℕ) : z28 f (fun i => z133 (z i) n) =
      z96 f (fun i => z133 (z i) n) (z79 z) :=
    z163 f _ _ (fun i => (z421 _ _).trans (z110 z i))
  simp_rw [he]
  change Tendsto _ _ (𝓝 (z96 f z (z79 z)))
  unfold z96
  apply tendsto_finsetSum
  intro x _
  exact (tendsto_finsetProd _ (fun i _ => z307 (z i) (x i) (hz i (x i)))).mul
    tendsto_const_nhds
def z352 {b : ℕ} (D : z53 b) : Prop :=
  ∀ i j : Fin b, i ≠ j → ∀ (z : Fin b → H →₀ ℕ) (x y : H →₀ ℕ),
    z23 D i j (z49 ∘ z) (z49 x) (z49 x) *
      z23 D i j (z49 ∘ z) (z49 y) (z49 y) ≤
        z23 D i j (z49 ∘ z) (z49 x) (z49 y) ^ 2
theorem z428 {α β : Type} {b : ℕ} (f : α → β) (i j : Fin b) (z : Fin b → α)
    (x y : α) :
    Function.update (Function.update (f ∘ z) i (f x)) j (f y) =
      f ∘ Function.update (Function.update z i x) j y := by
  ext1 k
  by_cases h : k = j
  · simp [h]
  by_cases h' : k = i
  · simp only [Function.comp_apply, Function.update_of_ne h]
    simp [h']
  simp [Function.update_of_ne h, Function.update_of_ne h']
theorem z414 {b : ℕ} (i j : Fin b) (z : Fin b → z11) (x y : z11)
    (hz : ∀ i g, 0 ≤ z i g) (hx : ∀ g, 0 ≤ x g) (hy : ∀ g, 0 ≤ y g) :
    ∀ k g, 0 ≤ Function.update (Function.update z i x) j y k g := by
  intro k g
  by_cases h : k = j
  · simpa [h] using hy g
  rw [Function.update_of_ne h]
  by_cases h' : k = i
  · simpa [h'] using hx g
  rw [Function.update_of_ne h']
  exact hz k g
open Filter Topology in
theorem z638 {b : ℕ} (f : (Fin b → H) → ℝ)
    (hf : z352 (z28 f)) (i j : Fin b) (hij : i ≠ j)
    (z : Fin b → z11) (hz : ∀ i g, 0 ≤ z i g) (x y : z11)
    (hx : ∀ g, 0 ≤ x g) (hy : ∀ g, 0 ≤ y g) :
    z23 (z28 f) i j z x x * z23 (z28 f) i j z y y ≤
      z23 (z28 f) i j z x y ^ 2 := by
  let u := fun (n : ℕ) (w : z11) => z133 w n
  let v := fun (n : ℕ) (w : z11) => z245 w n
  let q := fun n a c => z23 (z28 f) i j (u n ∘ z) (u n a) (u n c)
  have hq (a c) (ha : ∀ g, 0 ≤ a g) (hc : ∀ g, 0 ≤ c g) :
      Tendsto (fun n => q n a c) atTop (𝓝 (z23 (z28 f) i j z a c)) := by
    simp only [q, z23, z428]
    exact z309 f _ (z414 i j z a c hz ha hc)
  apply le_of_tendsto_of_tendsto ((hq x x hx hx).mul (hq y y hy hy)) ((hq x y hx hy).pow 2)
  apply Eventually.of_forall
  intro n
  let r := ((n : ℝ) + 1)⁻¹ ^ b
  have h (a c : z11) : q n a c =
      r * z23 (z28 f) i j (z49 ∘ (v n ∘ z)) (z49 (v n a)) (z49 (v n c)) := by
    simp only [q, z23, z428]
    change z28 f (fun k => ((n : ℝ) + 1)⁻¹ •
      z49 (v n (Function.update (Function.update z i a) j c k))) = _
    rw [MultilinearMap.map_smul_univ _ (fun _ => ((n : ℝ) + 1)⁻¹)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  change q n x x * q n y y ≤ q n x y ^ 2
  rw [h, h, h, mul_pow, mul_mul_mul_comm]
  rw [← sq]
  exact mul_le_mul_of_nonneg_left (hf i j hij (v n ∘ z) (v n x) (v n y)) (sq_nonneg r)
theorem mdSymm {b : ℕ} (f : (Fin b → H) → ℝ)
    (hf : ∀ (σ : Equiv.Perm (Fin b)) (x : Fin b → H), f (x ∘ σ) = f x)
    (σ : Equiv.Perm (Fin b)) (z : Fin b → z11) :
    z28 f (z ∘ σ) = z28 f z := by
  classical
  change z96 f (z ∘ σ) (z79 _) = z96 f z (z79 z)
  rw [z163 f (z ∘ σ) (z79 z) (fun i => z110 z (σ i))]
  symm
  unfold z96
  apply Finset.sum_bij' (fun x _ => x ∘ σ) (fun x _ => x ∘ σ.symm)
  · intro x hx
    exact (z101 _ _).mpr (fun i => (z101 _ _).mp hx (σ i))
  · intro x hx
    exact (z101 _ _).mpr (fun i => (z101 _ _).mp hx (σ.symm i))
  · intro x _
    funext i
    simp
  · intro x _
    funext i
    simp
  · intro x _
    rw [hf]
    exact congrArg (· * f x) (Equiv.prod_comp σ (fun i => z i (x i))).symm
theorem mdFlip {b : ℕ} (i j : Fin b) (hij : i ≠ j)
    (z : Fin b → z11) (x y : z11) :
    Function.update (Function.update z i x) j y ∘ Equiv.swap i j =
      Function.update (Function.update z i y) j x := by
  funext k
  by_cases hi : k = i
  · simp [hi, hij]
  by_cases hj : k = j
  · simp [hj, hij]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj, Function.update_of_ne hi,
    Function.update_of_ne hj]
theorem mdGood {b : ℕ} (f : (Fin b → H) → ℝ)
    (hp : ∀ x, 0 < f x) (hn : f (fun _ => 1) = 1)
    (hs : ∀ (σ : Equiv.Perm (Fin b)) (x : Fin b → H), f (x ∘ σ) = f x)
    (hi : ∀ (g : H) (x : Fin b → H), f (fun i => g * x i) = f x)
    (hc : ∀ g h : H, ∃ c : ℝ, 0 < c ∧ ∀ (i : Fin b) (x : Fin b → H),
      f (Function.update x i g) ≤ c * f (Function.update x i h))
    (hf : z352 (z28 f)) : z32 (z28 f) := by
  refine ⟨by simpa only [z188] using hp, by rwa [z188], by simpa only [z188] using hs,
    by simpa only [z188] using hi, by simpa only [z188] using hc, ?_⟩
  intro i j hij z hz
  apply z732 (z23 (z28 f) i j z) _ _ _ _ (z638 f hf i j hij z hz)
  · intro u v w
    simp only [z23, Function.update_comm hij, MultilinearMap.map_update_add]
  · intro r u w
    simp only [z23, Function.update_comm hij, MultilinearMap.map_update_smul, smul_eq_mul]
  · intro u v
    unfold z23
    rw [← mdSymm f hs (Equiv.swap i j) (Function.update (Function.update z i u) j v),
      mdFlip i j hij]
  · intro u v hu hv
    let w := Function.update (Function.update z i u) j v
    change 0 ≤ z96 f w (z79 w)
    exact Finset.sum_nonneg (fun x _ => mul_nonneg
      (Finset.prod_nonneg (fun k _ => z414 i j z u v hz hu hv k (x k))) (hp x).le)
theorem z524 (g : ℕ → ℕ) (d : ℕ)
    (low : ∀ j, j * d ≤ g j)
    (conv : ∀ j, g (j+1) + g (j+1) ≤ g j + g (j+2))
    (top : ∃ k, ∀ j ≥ k, g j = j * d)
    (m : ℕ) (hm : g 0 ≤ m) : g m = m * d := by
  let p (j : ℕ) := g j - j*d
  have cv (j : ℕ) : p (j+1) + p (j+1) ≤ p j + p (j+2) := by
    have a := low (j+1)
    have b := low (j+2)
    have c := low j
    have h := conv j
    unfold p
    have he : (j+1)*d = j*d+d := Nat.succ_mul j d
    have he' : (j+2)*d = j*d+d+d := by ring
    rw [he] at a
    rw [he'] at b
    simp only [he,he']
    omega
  obtain ⟨k,hk⟩ := top
  have dec (i : ℕ) (hi : 0 < p (i+1)) : p (i+1) < p i := by
    by_contra! h
    have inc (j : ℕ) : 0 < p (i+j+1) ∧ p (i+j) ≤ p (i+j+1) := by
      induction j with
      | zero => exact ⟨hi,h⟩
      | succ j ih =>
        have ht := cv (i+j)
        have hstep : p (i+j+1) ≤ p (i+j+2) := by
          exact Nat.le_of_add_le_add_left (ht.trans (Nat.add_le_add_right ih.2 _))
        exact ⟨ih.1.trans_le hstep, hstep⟩
    have he := (inc k).1
    unfold p at he
    rw [hk _ (by omega)] at he
    omega
  have bound (j : ℕ) (h : 0 < p j) : p j + j ≤ p 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h' := dec j h
      exact le_trans (show p (j+1) + (j+1) ≤ p j + j by omega) (ih (h.trans h'))
  have h0 : p 0 ≤ m := by simpa [p] using hm
  have hz : p m = 0 := by
    by_contra! h
    have := bound m (by omega)
    omega
  unfold p at hz
  exact Nat.le_antisymm (by omega) (low m)
abbrev z4 (n : ℕ) := Submodule ℚ (z6 n)
def mdX {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n)) (g : H) : z4 n :=
  1 ⊔ Submodule.span ℚ (Set.range (fun x : ↥v => ρ g x.val))
theorem z238 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n)) (g : H)
    (x : ↥v) : ρ g x.val ∈ mdX ρ v g :=
  (show Submodule.span ℚ (Set.range (fun y : ↥v => ρ g y.val)) ≤ mdX ρ v g from
    le_sup_right) (Submodule.subset_span ⟨x, rfl⟩)
inductive z5 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (X : H → Submodule K E) : Submodule K E → Prop
  | one : z5 X 1
  | atom (g : H) : z5 X (X g)
  | join {A B} : z5 X A → z5 X B → z5 X (A ⊔ B)
  | mul {A B} : z5 X A → z5 X B → z5 X (A * B)
theorem z27 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {A B C D : Submodule K E} (h : A ≤ B) (k : C ≤ D) :
    A * C ≤ B * D := by
  apply Submodule.mul_le.mpr
  exact fun _ ha _ hc => Submodule.mul_mem_mul (h ha) (k hc)
theorem z105 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (A : Submodule K E) {B : Submodule K E} (h : 1 ≤ B) :
    A ≤ A * B := by
  simpa only [mul_one] using z27 (le_refl A) h
theorem z52 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V : Submodule K E} (h : 1 ≤ V) {j k : ℕ} (hk : j ≤ k) :
    V ^ j ≤ V ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [pow_succ]
    exact ih.trans (z105 _ h)
theorem z131 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V : Submodule K E} (h : 1 ≤ V) (k : ℕ) : 1 ≤ V ^ k := by
  simpa using z52 h (Nat.zero_le k)
theorem z119 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {X : H → Submodule K E} (hx : ∀ g, 1 ≤ X g)
    {A : Submodule K E} (ha : z5 X A) : 1 ≤ A := by
  induction ha with
  | one => exact le_rfl
  | atom g => exact hx g
  | join _ _ ih _ => exact ih.trans le_sup_left
  | mul _ _ ih jh => exact ih.trans (z105 _ jh)
theorem z12 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {X : H → Submodule K E} {A : Submodule K E}
    (ha : z5 X A) (k : ℕ) : z5 X (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one
  | succ k ih => rw [pow_succ]; exact .mul ih ha
theorem z213 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n))
    (hv : z93 ρ v) (g h : H) : ∃ k : ℕ, mdX ρ v g ≤ mdX ρ v h ^ k := by
  classical
  let V := mdX ρ v h
  have hV : 1 ≤ V := le_sup_left
  let S : Subring (z6 n) := {
    carrier := {x | ∃ k : ℕ, ρ h x ∈ V ^ k}
    one_mem' := by
      refine ⟨0, ?_⟩
      rw [map_one]
      exact Submodule.one_le.mp (z131 hV 0)
    zero_mem' := ⟨0, by rw [map_zero]; exact Submodule.zero_mem _⟩
    neg_mem' := by
      rintro x ⟨k,hk⟩
      exact ⟨k, by rw [map_neg]; exact Submodule.neg_mem _ hk⟩
    add_mem' := by
      rintro x y ⟨i,hx⟩ ⟨j,hy⟩
      refine ⟨i+j, ?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (z52 hV (Nat.le_add_right i j) hx)
        (z52 hV (Nat.le_add_left j i) hy)
    mul_mem' := by
      rintro x y ⟨i,hx⟩ ⟨j,hy⟩
      refine ⟨i+j, ?_⟩
      rw [map_mul]
      have hin : V^i * V^j ≤ V^(i+j) := (pow_add V i j).ge
      exact hin (Submodule.mul_mem_mul hx hy) }
  have hs : Subring.closure (v : Set (z6 n)) ≤ S := by
    apply Subring.closure_le.mpr
    intro x hx
    have hin : V ≤ V^1 := (pow_one V).ge
    exact ⟨1, hin (z238 ρ v h ⟨x,hx⟩)⟩
  have hx (x : ↥v) : ∃ k : ℕ, ρ g x.val ∈ V ^ k := by
    obtain ⟨k,hk⟩ := hs (hv (h⁻¹*g) x.val x.property)
    have he : ρ h (ρ (h⁻¹*g) x.val) = ρ g x.val := by
      change (ρ h * ρ (h⁻¹*g)) x.val = _
      rw [← map_mul, mul_inv_cancel_left]
    exact ⟨k, he ▸ hk⟩
  choose k hk using hx
  refine ⟨Finset.univ.sup k, sup_le (z131 hV _) (Submodule.span_le.mpr ?_)⟩
  rintro _ ⟨x,rfl⟩
  exact z52 hV (Finset.le_sup (f := k) (Finset.mem_univ x)) (hk x)
structure z173 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (X : H → Submodule K E) (d : Submodule K E → ℕ) : Prop where
  mono : ∀ {A B}, z5 X A → z5 X B → A ≤ B → d A ≤ d B
  mul : ∀ {A B}, z5 X A → z5 X B → d (A * B) = d A + d B
theorem z255 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {X : H → Submodule K E} {d : Submodule K E → ℕ}
    (hd : z173 X d) {A} (ha : z5 X A) (j : ℕ) : d (A ^ j) = j * d A := by
  induction j with
  | zero =>
    have h := hd.mul .one .one
    simp only [one_mul] at h
    rw [pow_zero, zero_mul]
    omega
  | succ j ih =>
    rw [pow_succ, hd.mul (z12 ha _) ha, ih, Nat.succ_mul]
theorem z100 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (A B C : Submodule K E) :
    (A ⊔ B) * C = A * C ⊔ B * C := by
  exact Submodule.sup_mul A B C
theorem z168 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (A B C : Submodule K E) :
    A * (B ⊔ C) = A * B ⊔ A * C := by
  rw [mul_comm, z100, mul_comm B, mul_comm C]
theorem z676 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V : Submodule K E} (A : Submodule K E) (hv : 1 ≤ V) (j : ℕ) :
    (A ⊔ V ^ (j+1)) * (A ⊔ V ^ (j+1)) ≤ (A ⊔ V ^ j) * (A ⊔ V ^ (j+2)) := by
  have hl : V ^ (j+1) ≤ V ^ (j+2) := z52 hv (Nat.le_succ _)
  have he : V ^ (j+1) * V ^ (j+1) = V ^ j * V ^ (j+2) := by
    rw [← pow_add, ← pow_add, show j+1+(j+1) = j+(j+2) by omega]
  rw [z100, z168, z168, he, mul_comm (V ^ (j+1)) A]
  have hc : A * V ^ (j+1) ≤ (A ⊔ V ^ j) * (A ⊔ V ^ (j+2)) :=
    z27 le_sup_left (hl.trans le_sup_right)
  exact sup_le (sup_le (z27 le_sup_left le_sup_left) hc)
    (sup_le hc (z27 le_sup_right le_sup_right))
theorem z519 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {X : H → Submodule K E} {d : Submodule K E → ℕ}
    (hd : z173 X d) {V A : Submodule K E} (hv : z5 X V) (hv1 : 1 ≤ V)
    (ha : z5 X A) (ha1 : 1 ≤ A) (hk : ∃ k : ℕ, A ≤ V ^ k)
    (m : ℕ) (hm : d A ≤ m) : d (A ⊔ V ^ m) = m * d V := by
  have hsys (j : ℕ) : z5 X (A ⊔ V ^ j) := .join ha (z12 hv j)
  refine z524 (fun j => d (A ⊔ V ^ j)) (d V) ?_ ?_ ?_ m ?_
  · intro j
    rw [← z255 hd hv j]
    exact hd.mono (z12 hv _) (hsys _) le_sup_right
  · intro j
    rw [← hd.mul (hsys _) (hsys _), ← hd.mul (hsys _) (hsys _)]
    exact hd.mono (.mul (hsys _) (hsys _)) (.mul (hsys _) (hsys _)) (z676 A hv1 j)
  · obtain ⟨k,hk⟩ := hk
    refine ⟨k, fun j hj => ?_⟩
    rw [sup_eq_right.mpr (hk.trans (z52 hv1 hj)), z255 hd hv j]
  · rwa [pow_zero, sup_eq_left.mpr ha1]
theorem z545 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {X : H → Submodule K E} {d : Submodule K E → ℕ}
    (hd : z173 X d) {T A B : Submodule K E} (ht : z5 X T) (ha : z5 X A) (hb : z5 X B)
    (hA : d (A ⊔ T) ≤ d T) (hB : d (B ⊔ T) ≤ d T) :
    d ((A ⊔ B) ⊔ T) ≤ d T := by
  have hle : ((A ⊔ B) ⊔ T) * T ≤ (A ⊔ T) * (B ⊔ T) := by
    rw [z100, z100, mul_comm B T]
    exact sup_le (sup_le (z27 le_sup_left le_sup_right) (z27 le_sup_right le_sup_left))
      (z27 le_sup_right le_sup_right)
  have h := hd.mono (.mul (.join (.join ha hb) ht) ht)
    (.mul (.join ha ht) (.join hb ht)) hle
  rw [hd.mul (.join (.join ha hb) ht) ht, hd.mul (.join ha ht) (.join hb ht)] at h
  omega
structure z216 {n b : ℕ} (X : H → z4 n)
    (d : (Fin b → z4 n) → ℕ) : Prop where
  pos : ∀ x : Fin b → H, 0 < d (X ∘ x)
  symm : ∀ (σ : Equiv.Perm (Fin b)) (z : Fin b → z4 n), (∀ i, z5 X (z i)) → d (z ∘ σ) = d z
  inv : ∀ (g : H) (x : Fin b → H), d (fun i => X (g * x i)) = d (X ∘ x)
  val : ∀ (i : Fin b) (z : Fin b → z4 n), (∀ k, z5 X (z k)) → z173 X (fun A => d (Function.update z i A))
  af : ∀ (i j : Fin b), i ≠ j → ∀ (z : Fin b → z4 n), (∀ k, z5 X (z k)) →
    ∀ A B, z5 X A → z5 X B →
      d (Function.update (Function.update z i A) j A) *
        d (Function.update (Function.update z i B) j B) ≤
          d (Function.update (Function.update z i A) j B) ^ 2
  size : ∀ W, z5 X W → X 1 ≤ W →
    Module.Finite ℚ W ∧ Module.finrank ℚ W ≤ (2 ^ b) * d (fun _ => W)
def z120 {n b : ℕ} (X : H → z4 n) (d : (Fin b → z4 n) → ℕ)
    (x : Fin b → H) : ℝ := (d (X ∘ x) : ℝ) / d (fun _ => X 1)
theorem z137 {α β : Type} {b : ℕ} (f : α → β) (i : Fin b)
    (z : Fin b → α) (x : α) :
    f ∘ Function.update z i x = Function.update (f ∘ z) i (f x) := by
  funext k
  by_cases h : k = i
  · simp [h]
  simp [Function.update_of_ne h]
theorem z621 {n b : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    (hv : z93 ρ v) {d : (Fin b → z4 n) → ℕ} (hd : z216 (mdX ρ v) d)
    (g h : H) : ∃ c : ℝ, 0 < c ∧ ∀ (i : Fin b) (x : Fin b → H),
      z120 (mdX ρ v) d (Function.update x i g) ≤
        c * z120 (mdX ρ v) d (Function.update x i h) := by
  let X := mdX ρ v
  obtain ⟨k, hk⟩ := z213 ρ v hv g h
  refine ⟨((k+1 : ℕ) : ℝ), by positivity, ?_⟩
  intro i x
  have he := hd.val i (X ∘ x) (fun j => .atom _)
  have hpow : X g ≤ X h ^ (k+1) :=
    hk.trans (z52 (show 1 ≤ X h from le_sup_left) (Nat.le_succ _))
  have hr : d (Function.update (X ∘ x) i (X g)) ≤
      (k+1) * d (Function.update (X ∘ x) i (X h)) := by
    exact (he.mono (.atom g) (z12 (.atom h) _) hpow).trans_eq
      (z255 he (.atom h) (k+1))
  unfold z120
  rw [z137, z137, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hr
def z30 {n : ℕ} (X : H → z4 n) (u : H →₀ ℕ) : z4 n :=
  u.prod (fun g k => X g ^ k)
theorem z109 {n : ℕ} (X : H → z4 n) (u : H →₀ ℕ) :
    z5 X (z30 X u) := by
  classical
  suffices ∀ s : Finset H, z5 X (∏ g ∈ s, X g ^ u g) from this u.support
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one
  | @insert g s hg ih =>
    rw [Finset.prod_insert hg]
    exact .mul (z12 (.atom g) _) ih
theorem z313 {n : ℕ} (X : H → z4 n) (g : H) :
    z30 X (Finsupp.single g 1) = X g := by
  simp [z30, Finsupp.prod_single_index]
theorem z388 {n : ℕ} (X : H → z4 n) (u v : H →₀ ℕ) :
    z30 X (u + v) = z30 X u * z30 X v := by
  exact Finsupp.prod_add_index' (fun g => pow_zero (X g)) (fun g i j => pow_add (X g) i j)
theorem z613 (u v : H →₀ ℕ) : z49 (u+v) = z49 u + z49 v := by
  ext g
  simp [z49]
theorem z418 (g : H) :
    z49 (Finsupp.single g 1) = Finsupp.single g 1 := by
  classical
  ext h
  by_cases hh : h = g
  · simp [hh, z49]
  simp [z49, Finsupp.single_eq_of_ne hh]
theorem z634 {b : ℕ} (F G : (Fin b → H →₀ ℕ) → ℝ)
    (hF : ∀ (z : Fin b → H →₀ ℕ) i x y, F (Function.update z i (x+y)) =
      F (Function.update z i x) + F (Function.update z i y))
    (hG : ∀ (z : Fin b → H →₀ ℕ) i x y, G (Function.update z i (x+y)) =
      G (Function.update z i x) + G (Function.update z i y))
    (he : ∀ x : Fin b → H, F (fun i => Finsupp.single (x i) 1) =
      G (fun i => Finsupp.single (x i) 1)) (z : Fin b → H →₀ ℕ) : F z = G z := by
  classical
  suffices ∀ s : Finset (Fin b), ∀ w : Fin b → H →₀ ℕ,
      (∀ k ∉ s, ∃ g, w k = Finsupp.single g 1) → F w = G w from
    this Finset.univ z (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w hw
    choose g hg using fun k => hw k (Finset.notMem_empty k)
    rw [show w = fun i => Finsupp.single (g i) 1 from funext hg]
    exact he _
  | @insert i s hi ih =>
    intro w hw
    have hb (g : H) : F (Function.update w i (Finsupp.single g 1)) =
        G (Function.update w i (Finsupp.single g 1)) := by
      apply ih
      intro k hk
      by_cases h : k = i
      · exact ⟨g, by simp [h]⟩
      rw [Function.update_of_ne h]
      exact hw k (by simp [h,hk])
    let P (x : H →₀ ℕ) := F (Function.update w i x) = G (Function.update w i x)
    have h0 : P 0 := by
      have hf := hF w i 0 0
      have hg := hG w i 0 0
      rw [zero_add] at hf hg
      unfold P
      linarith
    have ha (x y : H →₀ ℕ) (hx : P x) (hy : P y) : P (x+y) := by
      unfold P at *
      rw [hF, hG, hx, hy]
    have hall (x : H →₀ ℕ) : P x := by
      induction x using Finsupp.induction_linear with
      | zero => exact h0
      | add _ _ hx hy => exact ha _ _ hx hy
      | single g k =>
        induction k with
        | zero => simpa using h0
        | succ k ih =>
          rw [Finsupp.single_add]
          exact ha _ _ ih (hb g)
    simpa only [P, Function.update_eq_self] using hall (w i)
theorem z564 {n b : ℕ} {X : H → z4 n} {d : (Fin b → z4 n) → ℕ}
    (hd : z216 X d) (z : Fin b → H →₀ ℕ) :
    z28 (z120 X d) (z49 ∘ z) = (d (z30 X ∘ z) : ℝ) / d (fun _ => X 1) := by
  refine z634 (fun w => z28 (z120 X d) (z49 ∘ w))
    (fun w => (d (z30 X ∘ w) : ℝ) / d (fun _ => X 1)) ?_ ?_ ?_ z
  · intro w i u v
    simp only [z137, z613, MultilinearMap.map_update_add]
  · intro w i u v
    have he := hd.val i (z30 X ∘ w) (fun k => z109 X _)
    have h : d (Function.update (z30 X ∘ w) i (z30 X u * z30 X v)) =
        d (Function.update (z30 X ∘ w) i (z30 X u)) +
          d (Function.update (z30 X ∘ w) i (z30 X v)) :=
      he.mul (z109 _ _) (z109 _ _)
    simp only [z137, z388, h, Nat.cast_add, add_div]
  · intro x
    simp only [Function.comp_def, z418, z313]
    exact z188 (z120 X d) x
theorem mdAF {n b : ℕ} {X : H → z4 n} {d : (Fin b → z4 n) → ℕ}
    (hd : z216 X d) : z352 (z28 (z120 X d)) := by
  intro i j hij z x y
  have h (u v : H →₀ ℕ) :
      z23 (z28 (z120 X d)) i j (z49 ∘ z) (z49 u) (z49 v) =
      (d (Function.update (Function.update (z30 X ∘ z) i (z30 X u)) j
        (z30 X v)) : ℝ) / d (fun _ => X 1) := by
    rw [z23, z428, z564 hd, z137, z137]
  simp only [h, div_pow, div_mul_div_comm]
  rw [sq ((d (fun _ => X 1)) : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hd.af i j hij (z30 X ∘ z) (fun _ => z109 _ _) _ _
    (z109 X x) (z109 X y)
def z66 {n : ℕ} (b : ℕ) (V W : z4 n) (k : ℕ) (i : Fin b) : z4 n :=
  if i.val < k then W else V
theorem z194 {n b : ℕ} (V W : z4 n) {k : ℕ} (hk : k < b) :
    Function.update (z66 b V W k) (⟨k, hk⟩ : Fin b) W = z66 b V W (k+1) := by
  funext i
  by_cases h : i = ⟨k, hk⟩
  · simp [h, z66]
  rw [Function.update_of_ne h]
  have hn : i.val ≠ k := fun e => h (Fin.ext e)
  simp only [z66, show i.val < k+1 ↔ i.val < k by omega]
theorem z196 {n b : ℕ} (V W : z4 n) {k : ℕ} (i : Fin b) (hi : k ≤ i.val) :
    Function.update (z66 b V W k) i V = z66 b V W k := by
  have he : z66 b V W k i = V := if_neg (not_lt_of_ge hi)
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self, he]
  exact Function.update_of_ne h _ _
theorem z338 {n b : ℕ} {X : H → z4 n} {W} (hw : z5 X W)
    (k : ℕ) (i : Fin b) : z5 X (z66 b (X 1) W k i) := by
  unfold z66
  split
  · exact hw
  · exact .atom _
theorem z420 {n b : ℕ} {X : H → z4 n} {d : (Fin b → z4 n) → ℕ}
    (hb : 0 < b) (hd : z216 X d) {W} (hw : z5 X W) (hle : X 1 ≤ W)
    (M : ℕ) (hm : d (z66 b (X 1) W 1) ≤ d (fun _ => X 1) * M) :
    d (fun _ => W) ≤ d (fun _ => X 1) * M ^ b := by
  let L := z66 b (X 1) W
  have hzero : L 0 = fun _ => X 1 := by funext i; simp [L, z66]
  have hlast : L b = fun _ => W := by funext i; simp [L, z66, i.isLt]
  have hp (k : ℕ) (hk : k ≤ b) : 0 < d (L k) := by
    induction k with
    | zero =>
      rw [hzero]
      exact hd.pos (fun _ => 1)
    | succ k ih =>
      have hs := hd.val (⟨k, hk⟩ : Fin b) (L k) (z338 hw k)
      have h : d (Function.update (L k) ⟨k, hk⟩ (X 1)) ≤
          d (Function.update (L k) ⟨k, hk⟩ W) := hs.mono (.atom 1) hw hle
      unfold L at h
      rw [z196 _ _ (⟨k, hk⟩ : Fin b) (le_refl k), z194] at h
      exact (ih (by omega)).trans_le h
  have hl (k : ℕ) (hk : k+2 ≤ b) : d (L k) * d (L (k+2)) ≤ d (L (k+1)) ^ 2 := by
    have hk' : k < b := by omega
    have hj : k+1 < b := hk
    have hij : (⟨k, hk'⟩ : Fin b) ≠ ⟨k+1, hj⟩ := by simp
    have h := hd.af _ _ hij (L k) (z338 hw k) W (X 1) hw (.atom 1)
    unfold L at h
    rw [z194, z194, z196 _ _ (⟨k, hk'⟩ : Fin b) (le_refl k),
      z196 _ _ (⟨k+1, hj⟩ : Fin b) (Nat.le_succ k),
      z196 _ _ (⟨k+1, hj⟩ : Fin b) (le_refl (k+1)), mul_comm] at h
    exact h
  have hm' : d (L 1) ≤ d (L 0) * M := by rw [hzero]; exact hm
  have h := z517 hb (fun k => (d (L k) : ℝ))
    (fun i hi => by exact_mod_cast hp i hi) (fun i hi => by exact_mod_cast hl i hi)
    M (by positivity) (by exact_mod_cast hm')
  rw [hzero, hlast] at h
  exact_mod_cast h
theorem z612 {n : ℕ} {X : H → z4 n} {d : z4 n → ℕ}
    (hd : z173 X d) (hx : ∀ g, 1 ≤ X g) (hk : ∀ g, ∃ k : ℕ, X g ≤ X 1 ^ k)
    (m : ℕ) (J : Finset H) (hJ : ∀ g ∈ J, d (X g) ≤ m) :
    ∃ W, z5 X W ∧ (∀ g ∈ J, X g ≤ W) ∧ d W ≤ m * d (X 1) := by
  classical
  let T := X 1 ^ m
  have ht : z5 X T := z12 (.atom _) _
  have hT : d T = m * d (X 1) := z255 hd (.atom _) _
  suffices ∃ W, z5 X W ∧ (∀ g ∈ J, X g ≤ W) ∧ d (W ⊔ T) ≤ d T by
    obtain ⟨W, hw, h, h'⟩ := this
    exact ⟨W, hw, h, (hd.mono hw (.join hw ht) le_sup_left).trans (h'.trans_eq hT)⟩
  induction J using Finset.induction_on with
  | empty => exact ⟨T, ht, by simp, by simp⟩
  | @insert g J hg ih =>
    obtain ⟨W, hw, hmem, hdw⟩ := ih (fun a ha => hJ a (Finset.mem_insert_of_mem ha))
    have he : d (X g ⊔ T) ≤ d T := by
      rw [hT]
      exact (z519 hd (.atom _) (hx 1) (.atom g) (hx g) (hk g) m
        (hJ _ (Finset.mem_insert_self _ _))).le
    refine ⟨X g ⊔ W, .join (.atom g) hw, ?_, z545 hd ht (.atom g) hw he hdw⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact le_sup_left
    · exact (hmem a ha).trans le_sup_right
theorem z481 {n b : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    (hv : z93 ρ v) (hb : 0 < b) {d : (Fin b → z4 n) → ℕ}
    (hd : z216 (mdX ρ v) d)
    (J : Finset H) (h1 : 1 ∈ J) (M : ℕ)
    (hM : ∀ g ∈ J, z120 (mdX ρ v) d (fun i => if i.val = 0 then g else 1) ≤ (M : ℝ)) :
    Module.finrank ℚ (z85 ρ v J) ≤
      (2 ^ b) * d (fun _ => mdX ρ v 1) * d (fun _ => mdX ρ v 1) ^ b * M ^ b := by
  let X := mdX ρ v
  let d0 := d (fun _ => X 1)
  let i : Fin b := ⟨0, hb⟩
  let r (A : z4 n) := d (Function.update (fun _ => X 1) i A)
  have h0 : 0 < d0 := hd.pos (fun _ => 1)
  have hr : z173 X r := hd.val i (fun _ => X 1) (fun _ => .atom 1)
  have he (A : z4 n) : r A = d (z66 b (X 1) A 1) := by
    have hz : (fun _ : Fin b => X 1) = z66 b (X 1) A 0 := by
      funext j
      simp [z66]
    unfold r
    rw [hz]
    exact congrArg d (z194 (X 1) A hb)
  have hrg (g : H) (hg : g ∈ J) : r (X g) ≤ M * d0 := by
    have h := hM g hg
    have eq : X ∘ (fun j : Fin b => if j.val = 0 then g else 1) = z66 b (X 1) (X g) 1 := by
      funext j
      by_cases hj : j.val = 0
      · simp [z66, hj]
      · simp [z66, hj, show ¬ j.val < 1 by omega]
    change ((d (X ∘ _) : ℕ) : ℝ) / (d0 : ℝ) ≤ (M : ℝ) at h
    rw [eq, ← he, div_le_iff₀ (show 0 < (d0 : ℝ) by exact_mod_cast h0)] at h
    exact_mod_cast h
  obtain ⟨W, hw, hm, hl⟩ := z612 hr (fun _ => le_sup_left)
    (fun g => z213 ρ v hv g 1) (M * d0) J hrg
  have hV := hm _ h1
  have hfirst : d (z66 b (X 1) W 1) ≤ d (fun _ => X 1) * (M * d0) := by
    have hr0 : r (X 1) = d0 := by
      unfold r d0
      apply congrArg d
      funext k
      by_cases h : k = i
      · simp [h]
      exact Function.update_of_ne h _ _
    rw [← he, mul_comm]
    rwa [hr0] at hl
  have hlast := z420 hb hd hw hV (M * d0) hfirst
  obtain ⟨hfin, hsize⟩ := hd.size W hw hV
  have hsub : z85 ρ v J ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, x⟩, rfl⟩
    exact hm _ g.property (z238 ρ v _ x)
  calc
    _ ≤ Module.finrank ℚ W := Submodule.finrank_mono hsub
    _ ≤ _ := hsize
    _ ≤ (2^b) * (d0 * (M * d0) ^ b) := Nat.mul_le_mul_left _ hlast
    _ = _ := by change _ = (2^b) * d0 * d0 ^ b * M ^ b; rw [mul_pow]; ring
theorem z667 {n b : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    (hv : z93 ρ v) (hb : 0 < b) {d : (Fin b → z4 n) → ℕ} (hd : z216 (mdX ρ v) d) :
    ∃ (b : ℕ) (_ : 0 < b) (D : z53 b), z32 D ∧
      ∃ A : ℕ, ∀ (S : Set H) (M : ℕ), (∀ g ∈ S, z60 D g ≤ (M : ℝ)) →
        Fits ρ v S (A * M ^ b) := by
  classical
  let X := mdX ρ v
  let d0 := d (fun _ => X 1)
  let f := z120 X d
  let D := z28 f
  have hp : 0 < (d0 : ℝ) := by exact_mod_cast (show 0 < d0 from hd.pos (fun _ => 1))
  have hD : z32 D := by
    refine mdGood f ?_ ?_ ?_ ?_ (z621 hv hd) (mdAF hd)
    · exact fun x => div_pos (by exact_mod_cast hd.pos x) hp
    · exact div_self hp.ne'
    · intro σ x
      exact congrArg (fun j : ℕ => (j : ℝ) / d0)
        (hd.symm σ (X ∘ x) (fun _ => .atom _))
    · intro g x
      exact congrArg (fun j : ℕ => (j : ℝ) / d0) (hd.inv g x)
  refine ⟨b, hb, D, hD, v.card * ((2^b) * d0 * d0 ^ b), ?_⟩
  intro S M hM
  by_cases hs : S.Nonempty
  · obtain ⟨g, hg⟩ := hs
    have hpos : 0 < (M : ℝ) := (hD.positive _).trans_le (hM g hg)
    have hm1 : (1 : ℝ) ≤ M := by
      have hnat : 1 ≤ M := Nat.succ_le_of_lt (by exact_mod_cast hpos)
      exact_mod_cast hnat
    have hi : ∀ a ∈ insert (1 : H) S, z60 D a ≤ (M : ℝ) := by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · simpa [z60, hD.normalized] using hm1
      · exact hM _ ha
    have hj (J : Finset H) (hJ : 1 ∈ J) (hj : ↑J ⊆ insert (1 : H) S) :
        Module.finrank ℚ (z85 ρ v J) ≤ (2^b) * d0 * d0 ^ b * M ^ b := by
      apply z481 hv hb hd J hJ M
      intro a ha
      have h := hi a (hj ha)
      rw [z60, show D = z28 f from rfl, z188] at h
      exact h
    obtain ⟨W, hw, hdw, hmem⟩ := z615 (ρ := ρ) (v := v) (Set.mem_insert _ _) hj
    rw [mul_assoc v.card]
    exact ⟨W, hw, hdw, fun a ha => hmem a (Set.mem_insert_of_mem _ ha)⟩
  · exact ⟨⊥, inferInstance, by simp, fun g hg => False.elim (hs ⟨g, hg⟩)⟩
abbrev z3 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (W : Submodule K E) := Module.finrank K W
theorem z164 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (A B : Submodule K E)
    [Module.Finite K A] [Module.Finite K B] : Module.Finite K ↥(A * B) := by
  rw [Module.Finite.iff_fg]
  exact (Module.Finite.iff_fg.mp (by infer_instance : Module.Finite K A)).mul
    (Module.Finite.iff_fg.mp (by infer_instance : Module.Finite K B))
theorem z258 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    : Module.Finite K ↥(1 : Submodule K E) := by
  rw [Submodule.one_eq_span]
  exact Module.Finite.span_of_finite K (Set.finite_singleton (1 : E))
theorem z65 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (V : Submodule K E) [Module.Finite K V] (k : ℕ) :
    Module.Finite K ↥(V ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact z258
  | succ k ih => rw [pow_succ]; exact z164 _ _
theorem z286 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n)) (g : H) :
    Module.Finite ℚ ↥(mdX ρ v g) := by
  have := z258 (K := ℚ) (E := z6 n)
  have := Module.Finite.span_of_finite ℚ
    (Set.finite_range (fun x : ↥v => ρ g x.val))
  unfold mdX
  infer_instance
theorem z124 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {A B : Submodule K E} [Module.Finite K B] (h : A ≤ B) :
    Module.Finite K A :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
def z18 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (V A : Submodule K E) : Prop := ∃ k : ℕ, A ≤ V ^ k
theorem z75 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A : Submodule K E} [Module.Finite K V] (h : z18 V A) :
    Module.Finite K A := by
  obtain ⟨k,hk⟩ := h
  have := z65 V k
  exact z124 hk
theorem z64 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A B : Submodule K E} (ha : z18 V A) (hb : z18 V B) :
    z18 V (A * B) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  exact ⟨k+l, by rw [pow_add]; exact z27 hk hl⟩
theorem z140 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {X : H → Submodule K E}
    (hV : 1 ≤ X 1) (hx : ∀ g, z18 (X 1) (X g)) {A} (ha : z5 X A) :
    z18 (X 1) A := by
  induction ha with
  | one => exact ⟨0, (pow_zero _).ge⟩
  | atom g => exact hx g
  | join _ _ ih jh =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := jh
    exact ⟨k+l, sup_le (hk.trans (z52 hV (Nat.le_add_right _ _)))
      (hl.trans (z52 hV (Nat.le_add_left _ _)))⟩
  | mul _ _ ih jh => exact z64 ih jh
def z17 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (x : E) (W : Submodule K E) : Submodule K E :=
  W.map (LinearMap.mulLeft K x)
def z145 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (J : Submodule K E) (x : E) (U : Submodule K E) : Submodule K E :=
  U ⊓ J.comap (LinearMap.mulLeft K x)
theorem z494 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {A B : Submodule K E} {x} (hx : x ∈ B) :
    z17 x A ≤ A * B := by
  rintro _ ⟨a, ha, rfl⟩
  change x * a ∈ A * B
  rw [mul_comm x]
  exact Submodule.mul_mem_mul ha hx
theorem z128 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {x : E} (hx : x ≠ 0) (U : Submodule K E) :
    z3 (z17 x U) = z3 U := by
  have hi : Function.Injective (LinearMap.mulLeft K x) :=
    fun _ _ he => mul_left_cancel₀ hx he
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft K x) hi U).finrank_eq.symm
theorem z674 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (J : Submodule K E) (x : E) (U : Submodule K E) :
    z17 x (z145 J x U) = J ⊓ z17 x U := by
  apply le_antisymm
  · rintro _ ⟨a, ⟨ha,hb⟩, rfl⟩
    exact ⟨hb, a, ha, rfl⟩
  · rintro _ ⟨hb, a, ha, rfl⟩
    exact ⟨a, ⟨ha,hb⟩, rfl⟩
theorem z182 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (J U : Submodule K E)
    [Module.Finite K J] [Module.Finite K U] {x : E} (hx : x ≠ 0) :
    z3 (J ⊔ z17 x U) + z3 (z145 J x U) = z3 J + z3 U := by
  have : Module.Finite K ↥(z17 x U) := by unfold z17; infer_instance
  rw [← z128 hx (z145 J x U), z674, ← z128 hx U]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _
theorem z382 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (A J U : Submodule K E)
    [Module.Finite K A] [Module.Finite K J] [Module.Finite K U]
    {x : E} (hx : x ≠ 0) :
    z3 ((J ⊔ z17 x U) * A) + z3 (z145 J x U * A) ≤
      z3 (J * A) + z3 (U * A) := by
  have := z164 J A
  have := z164 U A
  have : Module.Finite K ↥(z17 x (U * A)) := by unfold z17; infer_instance
  have : Module.Finite K ↥(z145 (J*A) x (U*A)) :=
    z124 (show z145 (J*A) x (U*A) ≤ U*A from inf_le_left)
  rw [← z182 (J*A) (U*A) hx, z100]
  apply Nat.add_le_add
  · apply Submodule.finrank_mono
    apply sup_le_sup_left
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hu,rfl⟩ a ha
    exact ⟨u*a, Submodule.mul_mem_mul hu ha, (mul_assoc x u a).symm⟩
  · apply Submodule.finrank_mono
    apply Submodule.mul_le.mpr
    rintro u ⟨hu,hj⟩ a ha
    refine ⟨Submodule.mul_mem_mul hu ha, ?_⟩
    change x * (u*a) ∈ J * A
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul hj ha
def z224 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (V A : Submodule K E) (d : ℕ) : Prop :=
  ∃ k : ℕ, ∀ U : Submodule K E, z18 V U → V ^ k ≤ U →
    z3 U + d ≤ z3 (U * A)
def z56 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (V A : Submodule K E) : ℕ :=
  sSup {d : ℕ | z224 V A d}
theorem z272 (f : ℕ → ℕ) (a e d k : ℕ)
    (up : ∀ j, f j ≤ a * j + e) (lo : ∀ j ≥ k, f j + d ≤ f (j+1)) : d ≤ a := by
  have hl (j : ℕ) : d * j ≤ f (k+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (Nat.add_le_add_right ih _).trans (lo _ (Nat.le_add_right _ _))
  by_contra! h
  let m := a*k+e+1
  have hu := (hl m).trans (up (k+m))
  have hb := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at hb
  rw [Nat.mul_add a k m] at hu
  omega
theorem z281 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A : Submodule K E} [Module.Finite K V]
    (hV : 1 ≤ V) {a e d : ℕ} (h : ∀ j : ℕ, z3 (V ^ j) ≤ a * j + e)
    {l : ℕ} (hl' : A ≤ V ^ l) (hl : z224 V A d) : d ≤ a * l := by
  obtain ⟨k,hk⟩ := hl
  apply z272 (fun j => z3 (V ^ (k+l*j))) _ (a*k+e) _ 0
  · intro j
    exact (h _).trans_eq (by ring)
  · intro j _
    have := z65 V (k+l*(j+1))
    refine (hk _ ⟨_,le_rfl⟩ (z52 hV (Nat.le_add_right k (l*j)))).trans ?_
    apply Submodule.finrank_mono
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add _ (k+l*j)]
    exact z27 le_rfl hl'
theorem z185 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A : Submodule K E} [Module.Finite K V]
    (hV : 1 ≤ V) {a e : ℕ} (h : ∀ j : ℕ, z3 (V ^ j) ≤ a * j + e)
    (ha : z18 V A) (ha1 : 1 ≤ A) : z224 V A (z56 V A) := by
  obtain ⟨l,hl⟩ := ha
  change sSup {d : ℕ | z224 V A d} ∈ {d : ℕ | z224 V A d}
  apply Nat.sSup_mem
  · refine ⟨0, 0, ?_⟩
    intro U hu _
    have := z75 (z64 hu (show z18 V A from ⟨l,hl⟩))
    exact Submodule.finrank_mono (z105 U ha1)
  · exact ⟨a*l, fun _ hx => z281 hV h hl hx⟩
theorem z187 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A : Submodule K E} [Module.Finite K V]
    (hV : 1 ≤ V) {a e : ℕ} (hgr : ∀ j : ℕ, z3 (V ^ j) ≤ a * j + e)
    (ha : z18 V A) (k : ℕ) :
    ∃ U : Submodule K E, z18 V U ∧ V ^ k ≤ U ∧
      z3 (U * A) ≤ z3 U + z56 V A := by
  by_contra! no
  have h : z224 V A (z56 V A + 1) := by
    refine ⟨k, fun U hu hk => ?_⟩
    exact no U hu hk
  have hbd : BddAbove {d : ℕ | z224 V A d} := by
    obtain ⟨l,hl⟩ := ha
    exact ⟨a*l, fun _ hx => z281 hV hgr hl hx⟩
  have hle : z56 V A + 1 ≤ z56 V A := le_csSup hbd h
  omega
theorem mcMax {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {W : Submodule K E} [Module.Finite K W]
    (P : Submodule K E → Prop) (h : ∃ U, U ≤ W ∧ P U) :
    ∃ J, J ≤ W ∧ P J ∧ ∀ T, T ≤ W → P T → J ≤ T → T ≤ J := by
  let E := {m : ℕ | ∃ U, U ≤ W ∧ P U ∧ z3 U = m}
  have hb : BddAbove E := by
    refine ⟨z3 W, ?_⟩
    rintro _ ⟨U,hU,_,rfl⟩
    exact Submodule.finrank_mono hU
  obtain ⟨U,hU,hP⟩ := h
  have hn : E.Nonempty := ⟨_,U,hU,hP,rfl⟩
  obtain ⟨J,hJ,hQ,he⟩ := Nat.sSup_mem hn hb
  refine ⟨J,hJ,hQ,fun T hT ht hj => ?_⟩
  have := z124 hT
  have hmem : z3 T ∈ E := ⟨T,hT,ht,rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le hj ((le_csSup hb hmem).trans he.ge)).ge
set_option maxHeartbeats 800000 in
theorem z256 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A U B : Submodule K E} [Module.Finite K V]
    (ha : z18 V A) (hu : z18 V U) (hb : 1 ≤ B)
    {k l d : ℕ} (hb' : B ≤ V ^ l) (hU : V ^ (k+l) ≤ U)
    (hl : ∀ T : Submodule K E, z18 V T → V ^ k ≤ T → z3 T + d ≤ z3 (T*A))
    (h : z3 (U*A) ≤ z3 U + d) :
    z3 (U*B*A) ≤ z3 (U*B) + d := by
  have hf := z64 hu (show z18 V B from ⟨l,hb'⟩)
  have := z75 hf
  have := z75 hu
  have := z75 ha
  let P (J : Submodule K E) := U ≤ J ∧ z3 (J*A) ≤ z3 J + d
  obtain ⟨J,hJ,⟨hju,hj⟩,hmax⟩ :=
    mcMax (W := U*B) P ⟨U,z105 U hb,le_rfl,h⟩
  have := z124 hJ
  suffices U*B ≤ J by rw [le_antisymm this hJ]; exact hj
  apply Submodule.mul_le.mpr
  intro u hu' x hx
  by_cases hzero : x = 0
  · simp [hzero]
  have hinf : V ^ k ≤ z145 J x U := by
    apply le_inf
    · exact (z105 _ (show 1 ≤ V ^ l from hb.trans hb')).trans
        (by rw [← pow_add]; exact hU)
    · intro a ha'
      apply hju
      apply hU
      rw [add_comm, pow_add]
      exact Submodule.mul_mem_mul (hb' hx) ha'
  have hlow := hl (z145 J x U)
    (by obtain ⟨j,hj'⟩ := hu; exact ⟨j,inf_le_left.trans hj'⟩) hinf
  have he := z182 J U hzero
  have hm := z382 A J U hzero
  have hle := hmax (J ⊔ z17 x U) (sup_le hJ (z494 hx))
    ⟨hju.trans le_sup_left, by omega⟩ le_sup_left
  rw [mul_comm]
  have hmap : z17 x U ≤ J := le_sup_right.trans hle
  exact hmap ⟨u,hu',rfl⟩
theorem z371 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A U : Submodule K E} [Module.Finite K V]
    (hV : 1 ≤ V) (ha : z18 V A) (hu : z18 V U)
    {k d : ℕ} (hU : V ^ (k+1) ≤ U)
    (hl : ∀ T : Submodule K E, z18 V T → V ^ k ≤ T → z3 T + d ≤ z3 (T*A))
    (h : z3 (U*A) ≤ z3 U + d) (t : ℕ) :
    z3 (U*V^t*A) ≤ z3 (U*V^t) + d := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ, ← mul_assoc U]
    exact z256 ha (z64 hu ⟨t,le_rfl⟩) hV (l := 1) (pow_one _).ge
      (hU.trans (z105 _ (z131 hV t))) hl ih
set_option maxHeartbeats 800000 in
theorem z685 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A B : Submodule K E} [Module.Finite K V]
    (hV : 1 ≤ V) {a e : ℕ} (h : ∀ j : ℕ, z3 (V ^ j) ≤ a * j + e)
    (ha : z18 V A) (ha1 : 1 ≤ A) (hb : z18 V B) (hb1 : 1 ≤ B) (r : ℕ) :
    ∃ J, z18 V J ∧ V ^ r ≤ J ∧ z3 (J*A) ≤ z3 J + z56 V A ∧
      z3 (J*A*B) ≤ z3 (J*A) + z56 V B := by
  obtain ⟨k,hk⟩ := z185 hV h ha ha1
  obtain ⟨l,hl⟩ := z185 hV h hb hb1
  obtain ⟨U,hu,hU,hu'⟩ := z187 hV h ha (k+1+r)
  obtain ⟨W,hw,hW,hw'⟩ := z187 hV h hb (l+1)
  have hu1 := (z131 hV _).trans hU
  have hw1 := (z131 hV _).trans hW
  have hu2 := (z52 hV (Nat.le_add_right (k+1) r)).trans hU
  have hu3 := (z52 hV (Nat.le_add_left r (k+1))).trans hU
  obtain ⟨p,hp⟩ := hw
  obtain ⟨q,hq⟩ := z64 hu ha
  let t := p+q
  have hut : V ^ (k+p) ≤ U * V ^ t := by
    rw [pow_add]
    exact z27 ((z52 hV (Nat.le_succ k)).trans hu2) (z52 hV (Nat.le_add_right _ _))
  have hwt : V ^ (l+q) ≤ W * V ^ t := by
    rw [pow_add]
    exact z27 ((z52 hV (Nat.le_succ l)).trans hW) (z52 hV (Nat.le_add_left _ _))
  have hu'lim := z64 hu (show z18 V (V^t) from ⟨_,le_rfl⟩)
  have hwlim : z18 V W := ⟨p,hp⟩
  have hw'lim := z64 hwlim (show z18 V (V^t) from ⟨_,le_rfl⟩)
  refine ⟨U * V ^ t * W, z64 hu'lim hwlim,
    (hu3.trans (z105 _ (z131 hV t))).trans (z105 _ hw1), ?_, ?_⟩
  · exact z256 ha hu'lim hw1 hp hut hk
      (z371 hV ha hu hu2 hk hu' t)
  · rw [show U * V ^ t * W * A = W * V ^ t * (U*A) by ac_rfl]
    exact z256 hb hw'lim (hu1.trans (z105 _ ha1)) hq hwt hl
      (z371 hV hb hwlim hW hl hw' t)
set_option maxHeartbeats 800000 in
theorem mcVal {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {X : H → Submodule K E} [Module.Finite K ↥(X 1)]
    (hx : ∀ g, 1 ≤ X g) (hx' : ∀ g, z18 (X 1) (X g))
    {a e : ℕ} (h : ∀ j : ℕ, z3 (X 1 ^ j) ≤ a * j + e) :
    z173 X (z56 (X 1)) := by
  let V := X 1
  have hV : 1 ≤ V := hx 1
  have ok {A} (ha : z5 X A) : z18 V A := z140 hV hx' ha
  have low {A} (ha : z5 X A) : z224 V A (z56 V A) :=
    z185 hV h (ok ha) (z119 hx ha)
  constructor
  · intro A B ha hb hab
    obtain ⟨k,hk⟩ := low ha
    obtain ⟨J,hj,hk',hm⟩ := z187 hV h (ok hb) k
    have := z75 (z64 hj (ok hb))
    exact Nat.le_of_add_le_add_left
      (((hk J hj hk').trans (Submodule.finrank_mono (z27 (le_refl J) hab))).trans hm)
  · intro A B ha hb
    apply le_antisymm
    · obtain ⟨k,hk⟩ := low (.mul ha hb)
      obtain ⟨J,hj,hk',hjA,hjB⟩ :=
        z685 hV h (ok ha) (z119 hx ha) (ok hb) (z119 hx hb) k
      have hle := hk J hj hk'
      rw [← mul_assoc] at hle
      change z56 V (A * B) ≤ z56 V A + z56 V B
      omega
    · obtain ⟨k,hk⟩ := low ha
      obtain ⟨l,hl⟩ := low hb
      obtain ⟨J,hj,hkl,hm⟩ := z187 hV h (ok (.mul ha hb)) (k+l)
      have h₁ := hk J hj ((z52 hV (Nat.le_add_right _ _)).trans hkl)
      have h₂ := hl _ (z64 hj (ok ha))
        (((z52 hV (Nat.le_add_left _ _)).trans hkl).trans (z105 _ (z119 hx ha)))
      rw [← mul_assoc] at hm
      change z56 V A + z56 V B ≤ z56 V (A * B)
      omega
set_option maxHeartbeats 800000 in
theorem z343 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (U W : Submodule K E)
    [Module.Finite K U] [Module.Finite K W] (hu : 1 ≤ U) (hw : 1 ≤ W) :
    ∃ J Y : Submodule K E, 1 ≤ J ∧ J ≤ U*W ∧ J*Y ≤ J ∧ Y ≤ W ∧
      z3 U + z3 W ≤ z3 J + z3 Y := by
  have := z164 U W
  let P (J : Submodule K E) := 1 ≤ J ∧ ∃ Y : Submodule K E, Y ≤ W ∧ J*Y ≤ U*W ∧
    z3 U + z3 W ≤ z3 J + z3 Y
  obtain ⟨J,hj,⟨hj1,Y,hy,hp,hm⟩,hmax⟩ :=
    mcMax (W := U*W) P ⟨U,z105 U hw,hu,W,le_rfl,le_rfl,le_rfl⟩
  have := z124 hj
  have := z124 hy
  refine ⟨J,Y,hj1,hj,?_,hy,hm⟩
  apply Submodule.mul_le.mpr
  intro x hx y hy'
  by_cases hz : x = 0
  · simp [hz]
  have hle : J ⊔ z17 x Y ≤ U*W := by
    apply sup_le hj
    rintro _ ⟨a,ha,rfl⟩
    exact hp (Submodule.mul_mem_mul hx ha)
  have hmul : (J ⊔ z17 x Y)*z145 J x Y ≤ U*W := by
    rw [z100]
    apply sup_le ((z27 le_rfl inf_le_left).trans hp)
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hu',rfl⟩ a ⟨_,ha⟩
    change x*u*a ∈ U*W
    rw [mul_right_comm]
    exact hp (Submodule.mul_mem_mul ha hu')
  have hback := hmax _ hle
    ⟨hj1.trans le_sup_left, z145 J x Y, inf_le_left.trans hy, hmul,
      hm.trans_eq (z182 J Y hz).symm⟩ le_sup_left
  have hmap : z17 x Y ≤ J := le_sup_right.trans hback
  exact hmap ⟨y,hy',rfl⟩
set_option maxHeartbeats 800000 in
theorem mcJump {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    (J Y Z : Submodule K E)
    [Module.Finite K J] [Module.Finite K Y] [Module.Finite K Z]
    (h : J*Y ≤ J) (h' : J < Z) (hz : Z*Y ≤ Z) :
    z3 J + z3 Y ≤ z3 Z := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (Z : Set (E)) ⊆ J from h'.not_ge)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx' (Submodule.zero_mem J)
  have he : z145 J x Y = ⊥ := by
    apply eq_bot_iff.mpr
    rintro y ⟨hy,hy'⟩
    change y = 0
    by_contra hy0
    have hle : z17 y J ≤ J := (z494 hy).trans h
    have heq := Submodule.eq_of_le_of_finrank_le hle (z128 hy0 J).ge
    have hm : x*y ∈ z17 y J := by rw [heq]; exact hy'
    obtain ⟨a,ha,he⟩ := hm
    change y*a = x*y at he
    rw [mul_comm x] at he
    exact hx' (mul_left_cancel₀ hy0 he ▸ ha)
  rw [← z182 J Y hx0, he]
  have hb : z3 (⊥ : Submodule K E) = 0 := by simp [z3]
  rw [hb,add_zero]
  apply Submodule.finrank_mono
  apply sup_le h'.le
  rintro _ ⟨a,ha,rfl⟩
  exact hz (Submodule.mul_mem_mul hx ha)
set_option maxHeartbeats 800000 in
theorem z327 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V J Y : Submodule K E}
    [Module.Finite K V] [Module.Finite K J] [Module.Finite K Y]
    (hV : 1 ≤ V) {a e : ℕ} (h : ∀ j : ℕ, z3 (J*V ^ j) ≤ a * j + e)
    (big : ∀ m : ℕ, ∃ j : ℕ, m < z3 (V ^ j))
    (hj : 1 ≤ J) (hy : J*Y ≤ J) : z3 Y ≤ a := by
  have hf (t : ℕ) : Module.Finite K ↥(J*V^t) := by
    have := z65 V t
    exact z164 _ _
  have st (t : ℕ) : J*V^t*Y ≤ J*V^t := by
    rw [mul_right_comm]
    exact z27 hy le_rfl
  apply z272 (fun j => z3 (J*V^j)) _ e _ 0 h
  intro j _
  have := hf j
  have := hf (j+1)
  apply mcJump _ _ _ (st j) _ (st (j+1))
  rw [pow_succ, ← mul_assoc J]
  apply lt_of_le_of_ne (z105 _ hV)
  intro he
  have hpow (i : ℕ) : V ^ i ≤ J*V^j := by
    induction i with
    | zero => rw [pow_zero]; exact hj.trans (z105 _ (z131 hV j))
    | succ i ih =>
      rw [pow_succ]
      exact (z27 ih le_rfl).trans he.ge
  obtain ⟨i,hi⟩ := big (z3 (J*V^j))
  exact (not_lt_of_ge (Submodule.finrank_mono (hpow i))) hi
theorem mcStab {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V J Y : Submodule K E}
    [Module.Finite K V] [Module.Finite K Y]
    (hV : 1 ≤ V) {a e : ℕ} (h : ∀ j : ℕ, z3 (V ^ j) ≤ a * j + e)
    (big : ∀ m : ℕ, ∃ j : ℕ, m < z3 (V ^ j))
    (hj : 1 ≤ J) (hl : z18 V J) (hy : J*Y ≤ J) : z3 Y ≤ a := by
  have := z75 hl
  obtain ⟨k,hk⟩ := hl
  apply z327 hV (a := a) (e := a*k+e) _ big hj hy
  intro j
  have := z65 V (k+j)
  calc
    _ ≤ z3 (V^(k+j)) := Submodule.finrank_mono (by rw [pow_add]; exact z27 hk le_rfl)
    _ ≤ _ := (h _).trans_eq (by ring)
theorem z611 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V W : Submodule K E} [Module.Finite K V]
    (hV : 1 ≤ V) {a e : ℕ} (h : ∀ j : ℕ, z3 (V ^ j) ≤ a * j + e)
    (big : ∀ m : ℕ, ∃ j : ℕ, m < z3 (V ^ j))
    (hw : z18 V W) (hw1 : 1 ≤ W) : z3 W ≤ z56 V W + a := by
  obtain ⟨U,hu,hU,hm⟩ := z187 hV h hw 0
  rw [pow_zero] at hU
  have := z75 hu
  have := z75 hw
  have := z164 U W
  obtain ⟨J,Y,hj,hj',hy,hy',hr⟩ := z343 U W hU hw1
  have := z124 hy'
  obtain ⟨k,hk⟩ := z64 hu hw
  have ht := mcStab hV h big hj ⟨k,hj'.trans hk⟩ hy
  have hs : z3 J ≤ z3 (U*W) := Submodule.finrank_mono hj'
  omega
theorem z40 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {A B : Submodule K E} (h : A ≤ B) (k : ℕ) : A^k ≤ B^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ]; exact z27 ih h
theorem z532 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n))
    (g : H) (j : ℕ) : z3 (mdX ρ v g ^ j) ≤ z3 (mdX ρ v 1 ^ j) := by
  let V := mdX ρ v 1
  let A := mdX ρ v g
  let e := (ρ g).restrictScalars ℚ
  let f := e.toLinearEquiv.toLinearMap
  have h1 : (1 : z4 n) ≤ Submodule.map f 1 := by
    apply Submodule.one_le.mpr
    exact ⟨1, Submodule.one_le.mp le_rfl, map_one e⟩
  have hA : A ≤ V.map f := by
    apply sup_le (h1.trans (Submodule.map_mono (show 1 ≤ V from le_sup_left)))
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨x.val,?_,rfl⟩
    have hx := z238 ρ v 1 x
    rw [map_one] at hx
    exact hx
  have hpow : A ^ j ≤ (V ^ j).map f :=
    (z40 hA j).trans_eq (Submodule.map_pow V e.toAlgHom j).symm
  have : Module.Finite ℚ V := z286 ρ v 1
  have := z65 V j
  exact (Submodule.finrank_mono hpow).trans_eq (e.toLinearEquiv.finrank_map_eq (V ^ j))
theorem mcAtom {n : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    (hv : z93 ρ v) {a e : ℕ} (h : ∀ j : ℕ, z3 (mdX ρ v 1 ^ j) ≤ a * j + e)
    (g : H) : z56 (mdX ρ v 1) (mdX ρ v g) ≤ a := by
  let X := mdX ρ v
  let V := X 1
  let A := X g
  have h1 : 1 ≤ V := le_sup_left
  have ha : 1 ≤ A := le_sup_left
  have := z286 ρ v 1
  have hl : z18 V A := z213 ρ v hv g 1
  obtain ⟨k,hk⟩ := z185 h1 h hl ha
  obtain ⟨l,hl'⟩ := z213 ρ v hv 1 g
  have hfk (r : ℕ) : V ^ r ≤ A ^ (l*r) :=
    (z40 hl' r).trans_eq (pow_mul A l r).symm
  apply z272 (fun j => z3 (A ^ j)) _ e _ (l*k)
    (fun j => (z532 ρ v g j).trans (h j))
  intro j hj
  refine le_trans ?_ (congrArg (fun W : z4 n => z3 W) (pow_succ A j)).ge
  exact hk _ (z140 (X := X) h1 (fun g => z213 ρ v hv g 1)
    (z12 (.atom g) j)) ((hfk k).trans (z52 ha hj))
set_option maxHeartbeats 800000 in
theorem z616 {n : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    (hv : z93 ρ v) {a e : ℕ} (h : ∀ j : ℕ, z3 (mdX ρ v 1 ^ j) ≤ a * j + e) :
    ∃ c : ℕ, ∀ J : Finset H, Module.finrank ℚ (z85 ρ v J) ≤ c := by
  let X := mdX ρ v
  let V := X 1
  have := z286 ρ v 1
  have hx (g : H) : 1 ≤ X g := le_sup_left
  have hx' (g : H) : z18 V (X g) := z213 ρ v hv g 1
  have hd := mcVal (X := X) hx hx' h
  suffices ∃ c : ℕ, ∀ W, z5 X W → z56 V W ≤ a * z56 V V → z3 W ≤ c by
    obtain ⟨c,hc⟩ := this
    refine ⟨c,fun J => ?_⟩
    obtain ⟨W,hw,hmem,hb⟩ := z612 hd hx hx' a J (fun g _ => mcAtom hv h g)
    have := z75 (z140 (hx 1) hx' hw)
    refine le_trans (Submodule.finrank_mono ?_) (hc W hw hb)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,x⟩,rfl⟩
    exact hmem _ g.property (z238 ρ v _ x)
  by_cases big : ∀ m : ℕ, ∃ j : ℕ, m < z3 (V ^ j)
  · refine ⟨a * z56 V V + a,fun W hw hb => ?_⟩
    exact (z611 (hx 1) h big (z140 (hx 1) hx' hw) (z119 hx hw)).trans
      (Nat.add_le_add_right hb _)
  · push Not at big
    obtain ⟨m,hm⟩ := big
    refine ⟨m,fun W hw _ => ?_⟩
    obtain ⟨k,hk⟩ := z140 (hx 1) hx' hw
    have := z65 V k
    exact (Submodule.finrank_mono hk).trans (hm k)
theorem z683 {n : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    (hv : z93 ρ v) {a e : ℕ} (h : ∀ j : ℕ, z3 (mdX ρ v 1 ^ j) ≤ a * j + e) :
    ∃ (b : ℕ) (_ : 0 < b) (D : z53 b), z32 D ∧
      ∃ A : ℕ, ∀ (S : Set H) (M : ℕ), (∀ g ∈ S, z60 D g ≤ (M : ℝ)) →
        Fits ρ v S (A * M ^ b) := by
  obtain ⟨c,hc⟩ := z616 hv h
  obtain ⟨U,hu,hd,hw⟩ := z615 (ρ := ρ) (v := v) (S := Set.univ)
    (Set.mem_univ 1) (fun J _ _ => hc J)
  refine ⟨1,one_pos,z207,z321,v.card * c,fun S M hM => ?_⟩
  by_cases hs : S.Nonempty
  · obtain ⟨g,hg⟩ := hs
    have hm := hM g hg
    rw [z60, z86] at hm
    have hpos : 1 ≤ M := by exact_mod_cast hm
    exact ⟨U,hu,hd.trans (Nat.le_mul_of_pos_right _ (pow_pos hpos _)),
      fun a _ => hw a (Set.mem_univ _)⟩
  · exact ⟨⊥, inferInstance, by simp, fun g hg => False.elim (hs ⟨g,hg⟩)⟩
set_option maxHeartbeats 800000 in
theorem z728 {K E : Type} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {V A : Submodule K E} [Module.Finite K V] (hV : 1 ≤ V) {a e : ℕ}
    (h : ∀ j : ℕ, z3 (V ^ j) ≤ a * j + e) (ha : 1 ≤ A) (hl : z18 V A)
    (hc : A = 1 ∨ z18 A V) {d : ℕ} (hd : z47 (fun j => z3 (A ^ j)) d) :
    z56 V A = d := by
  obtain ⟨f,hf⟩ := hd
  obtain ⟨k,hk⟩ := z185 hV h hl ha
  obtain ⟨l,hl'⟩ := hl
  apply le_antisymm
  · rcases hc with he | ⟨p,hp⟩
    · subst A
      have hle := hk (V^k) ⟨k,le_rfl⟩ le_rfl
      rw [mul_one] at hle
      omega
    have hpow : V^k ≤ A^(p*k) := by
      clear hk
      rw [pow_mul]
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_succ]; exact z27 ih hp
    have hlim (j : ℕ) : z18 V (A^j) := by
      induction j with
      | zero => exact ⟨0,by simp⟩
      | succ j ih => rw [pow_succ]; exact z64 ih ⟨l,hl'⟩
    apply z272 (fun j => z3 (A ^ j)) _ f _ (p*k) (fun j => (hf j).2)
    intro j hj
    rw [pow_succ]
    exact hk _ (hlim j) (hpow.trans (z52 ha hj))
  · obtain ⟨U,hu,hU,hm⟩ := z187 hV h (show z18 V A from ⟨l,hl'⟩) (k+l)
    have hu1 := (z131 hV _).trans hU
    have step (i : ℕ) : z18 V (U * A ^ i) ∧
        z3 (U*A^i*A) ≤ z3 (U*A^i) + z56 V A ∧
        z3 (U*A^i) ≤ z3 U + i * z56 V A := by
      induction i with
      | zero => simpa using (show z18 V U ∧ z3 (U*A) ≤ z3 U + z56 V A
          from ⟨hu,hm⟩)
      | succ i ih =>
        rw [pow_succ, ← mul_assoc U, Nat.succ_mul, ← Nat.add_assoc]
        exact ⟨z64 ih.1 ⟨l,hl'⟩, z256 ⟨l,hl'⟩ ih.1 ha hl'
          (hU.trans (z105 _ (z131 ha _))) hk ih.2.1,
          ih.2.1.trans (Nat.add_le_add_right ih.2.2 _)⟩
    by_contra! hbad
    let i := z3 U + f + 1
    have := z75 (step i).1
    have hsub : A ^ i ≤ U * A ^ i := by simpa using z27 hu1 (le_refl (A^i))
    have hb := (Submodule.finrank_mono hsub).trans (step i).2.2
    have hlo : d*i ≤ z3 U + i * z56 V A + f :=
      (hf i).1.trans (Nat.add_le_add_right hb f)
    have hmul := Nat.mul_le_mul_right i hbad
    rw [Nat.succ_mul, mul_comm (z56 V A)] at hmul
    omega
def z747 {n : ℕ} (X : H → z4 n) (d : z4 n → ℕ) : Prop :=
  ∃ (K E : Type) (_ : Field K) (_ : Field E) (_ : Algebra K E)
      (Y : H → Submodule K E) (P : z4 n → Submodule K E) (a e : ℕ),
    Module.Finite K ↥(Y 1) ∧ (∀ g, 1 ≤ Y g) ∧ (∀ g, z18 (Y 1) (Y g)) ∧
    (∀ j : ℕ, z3 (Y 1 ^ j) ≤ a * j + e) ∧
    (∀ A, z5 X A → z5 Y (P A)) ∧
    (∀ A B, z5 X A → z5 X B → A ≤ B → P A ≤ P B) ∧
    (∀ A B, z5 X A → z5 X B → P (A * B) = P A * P B) ∧
    (∀ A, z5 X A → P A = 1 ∨ z18 (P A) (Y 1)) ∧
    ∀ A, z5 X A → z47 (fun j => z3 (P A ^ j)) (d A)
theorem z625 {n : ℕ} {X : H → z4 n} {d : z4 n → ℕ}
    (h : z747 X d) : z173 X d := by
  obtain ⟨K,E,hK,hE,hA,Y,P,a,e,hf,hy,hl,hr,hs,hm,hp,hc,hg⟩ := h
  have hd := mcVal (X := Y) hy hl hr
  have he {A} (ha : z5 X A) : z56 (Y 1) (P A) = d A :=
    z728 (hy 1) hr (z119 hy (hs A ha)) (z140 (hy 1) hl (hs A ha))
      (hc A ha) (hg A ha)
  constructor
  · intro A B ha hb hab
    rw [← he ha, ← he hb]
    exact hd.mono (hs A ha) (hs B hb) (hm A B ha hb hab)
  · intro A B ha hb
    rw [← he (.mul ha hb), ← he ha, ← he hb, hp A B ha hb]
    exact hd.mul (hs A ha) (hs B hb)
structure z160 {K E : Type} [Field K] [Field E] [Algebra K E]
    (B A : Submodule K E) (t : ℕ) where
  value : ℕ → (Fin t → K) →ₗ[K] E
  image : LinearMap.range (value 0) ≤ A
  sep : ∀ u, (∀ j, value j u = 0) → u = 0
  deriv : ∀ x ∈ B, ∀ u, ∃ w, ∀ j, (∀ i ≤ j, value i u = 0) →
    value j w = x * value (j+1) u
def z115 {K E : Type} [Field K] [Field E] [Algebra K E]
    {B A : Submodule K E} {t : ℕ} (c : z160 B A t) (j : ℕ) :
    Submodule K (Fin t → K) where
  carrier := {u | ∀ i < j, c.value i u = 0}
  add_mem' := by
    intro u v hu hv i hi
    rw [map_add, hu i hi, hv i hi, add_zero]
  zero_mem' := fun i _ => map_zero _
  smul_mem' := by
    intro a u hu i hi
    rw [map_smul, hu i hi, smul_zero]
def z87 {K E : Type} [Field K] [Field E] [Algebra K E]
    {B A : Submodule K E} {t : ℕ} (c : z160 B A t) (j : ℕ) :
    Submodule K E := (z115 c j).map (c.value j)
theorem z607 {K E : Type} [Field K] [Field E] [Algebra K E]
    {B A : Submodule K E} {t : ℕ} (c : z160 B A t) (j : ℕ) :
    z87 c (j+1) * B ≤ z87 c j := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,hu,rfl⟩ x hx
  obtain ⟨w,hw⟩ := c.deriv x hx u
  refine ⟨w,?_,(hw j (fun i hi => hu i (by omega))).trans (mul_comm _ _)⟩
  intro i hi
  rw [hw i (fun k hk => hu k (by omega)), hu (i+1) (by omega), mul_zero]
theorem z178 {K E : Type} [Field K] [Field E] [Algebra K E]
    {B A : Submodule K E} {t : ℕ} (c : z160 B A t) (j : ℕ) :
    z87 c j * B ^ j ≤ A := by
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    rintro _ ⟨u,_,rfl⟩
    exact c.image ⟨u,rfl⟩
  | succ j ih =>
    rw [pow_succ', ← mul_assoc]
    refine le_trans ?_ ih
    apply Submodule.mul_le.mpr
    exact fun _ ha _ hb => Submodule.mul_mem_mul (z607 c j ha) hb
theorem mjEnd {K E : Type} [Field K] [Field E] [Algebra K E]
    {B A : Submodule K E} {t : ℕ} (c : z160 B A t) :
    ∃ k, z115 c k = ⊥ := by
  let f (i : ℕ) := Module.finrank K (z115 c i)
  obtain ⟨k,hk⟩ := Nat.sInf_mem (Set.range_nonempty f)
  have he (i : ℕ) (hi : k ≤ i) : z115 c i = z115 c k := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact fun _ hu j hj => hu j (lt_of_lt_of_le hj hi)
    · exact le_trans hk.le (Nat.sInf_le (Set.mem_range_self i))
  refine ⟨k,eq_bot_iff.mpr ?_⟩
  intro u hu
  apply c.sep u
  intro j
  have hmem : u ∈ z115 c (k+j+1) := by rw [he _ (by omega)]; exact hu
  exact hmem j (by omega)
theorem z439 {K E : Type} [Field K] [Field E] [Algebra K E]
    {B A : Submodule K E} {t : ℕ} (c : z160 B A t) (j : ℕ) :
    Module.finrank K (z87 c j) + Module.finrank K (z115 c (j+1)) =
      Module.finrank K (z115 c j) := by
  have he : z115 c (j+1) = z115 c j ⊓ LinearMap.ker (c.value j) := by
    apply le_antisymm
    · exact fun _ hu => ⟨fun i hi => hu i (by omega), hu j (by omega)⟩
    · rintro u ⟨hu,hv⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hu i h
      · exact hv
  rw [he]
  let P := z115 c j
  let f := c.value j
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hx : Function.Injective P.subtype := fun _ _ hij => Subtype.ext hij
  have heq := (Submodule.equivMapOfInjective P.subtype hx
    (Submodule.comap P.subtype (LinearMap.ker f))).finrank_eq
  rw [Submodule.map_comap_subtype] at heq
  rw [heq] at h
  exact h
theorem mjSum {K E : Type} [Field K] [Field E] [Algebra K E]
    {B A : Submodule K E} {t : ℕ} (c : z160 B A t) :
    ∃ k : ℕ, t = ∑ j ∈ Finset.range k, Module.finrank K (z87 c j) := by
  have h (m : ℕ) : (∑ j ∈ Finset.range m, Module.finrank K (z87 c j)) +
      Module.finrank K (z115 c m) = t := by
    induction m with
    | zero =>
      have he : z115 c 0 = ⊤ := top_unique (fun _ _ i hi => (Nat.not_lt_zero _ hi).elim)
      rw [he]
      simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc, z439]
      exact ih
  obtain ⟨k,hk⟩ := mjEnd c
  have hh := h k
  rw [hk] at hh
  exact ⟨k,by simpa using hh.symm⟩
set_option maxHeartbeats 800000 in
theorem z637 {K E : Type} [Field K] [Field E] [Algebra K E]
    {A : Submodule K E} [Module.Finite K A] {t : ℕ} (c : z160 A A t)
    (ha : 1 ≤ A) (hs : ¬ A ^ 2 ≤ A) : t ≤ 2 * Module.finrank K A := by
  have hz : z87 c 2 = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra hx0
    let f := LinearMap.mulLeft K x
    have hi : Function.Injective f := fun y z he => mul_left_cancel₀ hx0 he
    have hle : A ≤ A ^ 2 := by
      rw [sq]
      simpa only [mul_one] using (show A*1 ≤ A*A from
        Submodule.mul_le.mpr (fun _ h _ k => Submodule.mul_mem_mul h (ha k)))
    have hm : (A ^ 2).map f ≤ A := by
      rintro _ ⟨y,hy,rfl⟩
      exact z178 c 2 (Submodule.mul_mem_mul hx hy)
    have hh := (Submodule.map_mono hle (f := f)).trans hm
    have he := Submodule.eq_of_le_of_finrank_le hh
      (Submodule.equivMapOfInjective f hi A).finrank_eq.le
    apply hs
    intro y hy
    have hm' : f y ∈ A.map f := by rw [he]; exact hm ⟨y,hy,rfl⟩
    obtain ⟨z,hz,he'⟩ := hm'
    exact hi he' ▸ hz
  have he : z115 c 2 = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    apply c.sep
    intro i
    have h (j : ℕ) (hj : 2 ≤ j) : z87 c j = ⊥ := by
      induction j,hj using Nat.le_induction with
      | base => exact hz
      | succ j _ ih =>
        apply eq_bot_iff.mpr
        intro x hx
        have hm := z607 c j (Submodule.mul_mem_mul hx (Submodule.one_le.mp ha))
        rw [mul_one,ih] at hm
        exact hm
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < 2
      · exact hu i hi
      have hv : c.value i u ∈ z87 c i := ⟨u,ih,rfl⟩
      rw [h i (by omega)] at hv
      exact hv
  have h0 : z115 c 0 = ⊤ := top_unique (fun _ _ i hi => (Nat.not_lt_zero _ hi).elim)
  have h₀ := z439 c 0
  have h₁ := z439 c 1
  have k₀ : Module.finrank K (z87 c 0) ≤ Module.finrank K A := by
    apply Submodule.finrank_mono
    simpa using z178 c 0
  have k₁ : Module.finrank K (z87 c 1) ≤ Module.finrank K A := by
    apply Submodule.finrank_mono
    intro x hx
    have h := z178 c 1
    rw [pow_one] at h
    simpa using h (Submodule.mul_mem_mul hx (Submodule.one_le.mp ha))
  rw [h0] at h₀
  change Module.finrank K (z87 c 1) + Module.finrank K (z115 c 2) =
    Module.finrank K (z115 c 1) at h₁
  rw [he] at h₁
  simp at h₀ h₁
  omega
def z270 (K E : Type) [Field K] [Field E] [Algebra K E] (A : Submodule K E) (l : ℕ) : Prop :=
  ∀ U V : Submodule K E, Module.Finite K U → Module.Finite K V →
    z18 A U → z18 A V →
    U ≠ ⊥ → V ≠ ⊥ → Module.finrank K U + Module.finrank K V ≤
      Module.finrank K ↥(U*V) + l
theorem z586 {K E : Type} [Field K] [Field E] [Algebra K E]
    {U : Submodule K E} (hu : U ≠ ⊥) :
    ∃ x : E, x ≠ 0 ∧ 1 ≤ z17 x U := by
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  exact ⟨y⁻¹,inv_ne_zero hy0,Submodule.one_le.mpr ⟨y,hy,inv_mul_cancel₀ hy0⟩⟩
theorem z306 {K E : Type} [Field K] [Field E] [Algebra K E]
    {A : Submodule K E} {d : ℕ} (hd : 0 < d)
    (ha : z47 (fun j => z3 (A^j)) d) :
    ∀ m : ℕ, ∃ j : ℕ, m < z3 (A^j) := by
  obtain ⟨e,he⟩ := ha
  intro m
  let j := m+e+1
  have h : d*j ≤ z3 (A^j) + e := (he j).1
  have h' := Nat.le_mul_of_pos_left j hd
  exact ⟨j, by omega⟩
set_option maxHeartbeats 800000 in
theorem z627 {K E : Type} [Field K] [Field E] [Algebra K E]
    {A : Submodule K E} [Module.Finite K A] (ha : 1 ≤ A) {a : ℕ} (ha' : 0 < a)
    (hg : z47 (fun j => z3 (A^j)) a)
    : z270 K E A a := by
  intro U V hf hf' lu lv hu hv
  obtain ⟨x,hx,hxU⟩ := z586 hu
  obtain ⟨y,hy,hyV⟩ := z586 hv
  have : Module.Finite K ↥(z17 x U) := by unfold z17; infer_instance
  have : Module.Finite K ↥(z17 y V) := by unfold z17; infer_instance
  obtain ⟨J,Y,hj,hj',hs,hy',hr⟩ := z343 _ _ hxU hyV
  have := z164 U V
  have : Module.Finite K ↥(z17 (x*y) (U*V)) := by unfold z17; infer_instance
  have hl : J ≤ z17 (x*y) (U*V) := by
    apply hj'.trans
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hU,rfl⟩ _ ⟨v,hV,rfl⟩
    exact ⟨u*v,Submodule.mul_mem_mul hU hV,mul_mul_mul_comm x y u v⟩
  have := z124 hy'
  have hjf := z124 hl
  obtain ⟨k,hk⟩ := z64 lu lv
  have hun := z306 ha' hg
  obtain ⟨e,he'⟩ := hg
  have he (j : ℕ) : z3 (J*A^j) ≤ a*j+(a*k+e) := by
    have hm : J*A^j ≤ z17 (x*y) (A^(k+j)) := by
      rw [pow_add]
      apply Submodule.mul_le.mpr
      intro u hu' v hv'
      obtain ⟨w,hw,rfl⟩ := hl hu'
      exact ⟨w*v,Submodule.mul_mem_mul (hk hw) hv',mul_assoc _ _ _ |>.symm⟩
    have := z65 A (k+j)
    have : Module.Finite K ↥(z17 (x*y) (A^(k+j))) := by unfold z17; infer_instance
    apply (Submodule.finrank_mono hm).trans
    exact (z128 (mul_ne_zero hx hy) _).le.trans ((he' _).2.trans_eq (by ring))
  have ht := z327 ha he hun hj hs
  have hjr := (Submodule.finrank_mono hl).trans_eq (z128 (mul_ne_zero hx hy) _)
  rw [z128 hx, z128 hy] at hr
  exact hr.trans (Nat.add_le_add hjr ht)
theorem mjBase {K E : Type} [Field K] [Field E] [Algebra K E]
    {d : ℕ} {A : Submodule K E} [Module.Finite K A] (ha : 1 ≤ A) (hd : 0 < d)
    (hg : z47 (fun j => z3 (A^j)) d) : z3 A ≤ 2*d := by
  have hb := z306 hd hg
  obtain ⟨e,he⟩ := hg
  have h (j : ℕ) : z3 (A^j) ≤ d*j+e := (he j).2
  have hl : z18 A A := ⟨1,(pow_one _).ge⟩
  have ht := z611 ha h hb hl ha
  have hh := z281 ha h (l := 1) (pow_one A).ge (z185 ha h hl ha)
  omega
theorem mjMul {K E : Type} [Field K] [Field E] [Algebra K E]
    {U V U' V' : Submodule K E} (hu : U ≤ U') (hv : V ≤ V') : U*V ≤ U'*V' :=
  Submodule.mul_le.mpr fun _ ha _ hb => Submodule.mul_mem_mul (hu ha) (hv hb)
theorem z644 {K E : Type} [Field K] [Field E] [Algebra K E]
    {U V : Submodule K E} (hu : U ≠ ⊥) (hv : V ≠ ⊥) : U*V ≠ ⊥ := by
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  intro he
  have hm := Submodule.mul_mem_mul hx hy
  rw [he] at hm
  exact mul_ne_zero hx0 hy0 hm
theorem mjPow {K E : Type} [Field K] [Field E] [Algebra K E]
    {U V : Submodule K E} (hu : U ≤ V) (i : ℕ) : U ^ i ≤ V ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ]
    exact mjMul ih hu
theorem z444 {K E : Type} [Field K] [Field E] [Algebra K E]
    {U : Submodule K E} (hu : 1 ≤ U) (i : ℕ) : 1 ≤ U ^ i := by
  simpa using mjPow hu i
theorem mjIter {K E : Type} [Field K] [Field E] [Algebra K E]
    {A : Submodule K E} {l : ℕ} (hp : z270 K E A l) {U V : Submodule K E}
    (lu : z18 A U) (lv : z18 A V)
    (hf : Module.Finite K U) (hu : U ≠ ⊥) (hv : V ≠ ⊥)
    (m : ℕ) (hfin : Module.Finite K ↥(U ^ m * V)) :
    m * Module.finrank K U + Module.finrank K V ≤
      Module.finrank K ↥(U ^ m * V) + m*l := by
  have hpos (q : ℕ) : U^q * V ≠ ⊥ := by
    induction q with
    | zero => simpa using hv
    | succ q ih => rw [pow_succ', mul_assoc]; exact z644 hu ih
  induction m with
  | zero => rw [pow_zero U, one_mul]; simp
  | succ m ih =>
    rw [pow_succ', mul_assoc] at hfin ⊢
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
    let T := U^m * V
    let f : T →ₗ[K] ↥(U*T) :=
      ((LinearMap.mulLeft K x).comp T.subtype).codRestrict (U*T)
        (fun y => Submodule.mul_mem_mul hx y.property)
    have hi' : Function.Injective f := by
      intro a b he
      exact Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val he))
    have ht : Module.Finite K T := Module.Finite.of_injective f hi'
    have hi := ih ht
    have lm : z18 A (U^m) := by
      obtain ⟨k,hk⟩ := lu
      exact ⟨k*m, by rw [pow_mul]; exact z40 hk _⟩
    have hm := hp U (U ^ m * V) hf ht lu (z64 lm lv) hu (hpos m)
    rw [Nat.succ_mul, Nat.succ_mul]
    omega
set_option maxHeartbeats 800000 in
theorem z332 {K E : Type} [Field K] [Field E] [Algebra K E]
    {l : ℕ} (A B : Submodule K E) (hp : z270 K E A l) (lb : z18 A B)
    (_ha : 1 ≤ A) (hb : 1 ≤ B) (hf : ∀ q : ℕ, Module.Finite K ↥(A ^ q))
    {k t : ℕ} (c : z160 B (A ^ k) t) (j : ℕ)
    (hj : 0 < Module.finrank K (z87 c j)) (m : ℕ) :
    m * Module.finrank K (z87 c j) + Module.finrank K ↥(B^(j*m)) ≤
      Module.finrank K ↥(A^(k*m)) + m*l := by
  let U := z87 c j
  have hi : U ≤ A ^ k := by
    have h := (mjMul (le_refl U) (z444 hb j)).trans (z178 c j)
    simpa using h
  have hu : U ≠ ⊥ := by
    intro he
    change 0 < Module.finrank K U at hj
    rw [he] at hj
    simp at hj
  have := hf k
  have hu' : Module.Finite K U := Module.Finite.of_injective
    (Submodule.inclusion hi) (Submodule.inclusion_injective hi)
  have hv : B ^ (j*m) ≠ ⊥ := by
    intro he
    have hm := Submodule.one_le.mp (z444 hb (j*m))
    rw [he] at hm
    exact one_ne_zero hm
  have hh : U ^ m * B ^ (j*m) ≤ A ^ (k*m) := by
    rw [pow_mul B, ← mul_pow, pow_mul A]
    exact mjPow (z178 c j) m
  have := hf (k*m)
  have hf' : Module.Finite K ↥(U ^ m * B ^ (j*m)) := Module.Finite.of_injective
    (Submodule.inclusion hh) (Submodule.inclusion_injective hh)
  have lv : z18 A (B^(j*m)) := by
    obtain ⟨r,hr⟩ := lb
    exact ⟨r*(j*m), by rw [pow_mul A]; exact z40 hr _⟩
  exact (mjIter hp ⟨_,hi⟩ lv hu' hu hv m hf').trans
    (Nat.add_le_add_right (Submodule.finrank_mono hh) _)
set_option maxHeartbeats 800000 in
theorem z468 {W R : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    (h : z47 R d) (inc : ∀ i, W i + R i ≤ W (i+1)) :
    ∃ h : ℕ, ∀ m : ℕ, d * m ^ 2 ≤ 2 * W (m+h) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e+1, fun m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hu := inc (m+(e+1))
    have hl := (he (m+(e+1))).1
    have he' := Nat.le_mul_of_pos_left e hd
    rw [show m+1+(e+1) = m+(e+1)+1 by omega]
    nlinarith
def z600 (d a c : ℕ) : Prop :=
  ∃ (K E : Type) (_ : Field K) (_ : Field E) (_ : Algebra K E)
      (A B : Submodule K E) (W R : ℕ → ℕ),
    1 ≤ A ∧ 1 ≤ B ∧ Module.Finite K A ∧ 0 < a ∧
    z18 A B ∧
    z47 (fun m => Module.finrank K ↥(A^m)) a ∧
    z47 (fun m => Module.finrank K ↥(B^m)) c ∧
    0 < d ∧ z47 R d ∧ (∀ i, W i + R i ≤ W (i+1)) ∧
    ∀ k, Nonempty (z160 B (A^k) (W k))
theorem z574 {d a c : ℕ} (h : z600 d a c) : d*c ≤ a^2 := by
  obtain ⟨K,E,iK,iE,iA,A,B,W,R,ha,hb,hf,ha',hc,hA,hB,hd,hR,inc,hh⟩ := h
  obtain ⟨h,hl⟩ := z468 hd hR inc
  apply z592
  refine ⟨_,_,W,h,a,hA,hB,hl,fun k => ?_⟩
  obtain ⟨cut⟩ := hh k
  obtain ⟨m,hm⟩ := mjSum cut
  exact ⟨m,_,hm,z332 A B (z627 ha ha' hA) hc ha hb (z65 A) cut⟩
section
variable {n : ℕ} {X : H → z4 n}
abbrev z14 (n : ℕ) := Multiset (z4 n)
abbrev z171 (n : ℕ) := z14 n → z4 n → ℕ
def z44 (X : H → z4 n) (B : z4 n) := z5 X B ∧ z18 B (X 1)
def z10 (X : H → z4 n) (L : z14 n) := ∀ B ∈ L, z44 X B
def z24 (X : H → z4 n) (r : z171 n) (L : z14 n) :=
  BddAbove (Set.range fun j : ℕ => r L (X 1 ^ j))
def z42 (X : H → z4 n) (r : z171 n) (L : z14 n) :=
  sSup (Set.range fun j : ℕ => r L (X 1 ^ j))
def z25 {b : ℕ} (z : Fin b → z4 n) : z14 n :=
  Finset.univ.val.map z
structure z22 (X : H → z4 n) : Prop where
  one : ∀ g, 1 ≤ X g
  cmp : ∀ g h, z18 (X g) (X h)
  fin : Module.Finite ℚ ↥(X 1)
  large : ¬ ∃ a e : ℕ, ∀ j : ℕ, z3 (X 1 ^ j) ≤ a*j+e
theorem z495 {A B C : z4 n} (h : z18 A B) (k : z18 B C) :
    z18 A C := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨i*j, by rw [pow_mul]; exact hj.trans (z40 hi j)⟩
theorem z158 (p : z22 X) (g : H) : z44 X (X g) :=
  ⟨.atom _,p.cmp _ _⟩
theorem mpNone (p : z22 X) : ¬ z44 X 1 := by
  rintro ⟨_,j,h⟩
  rw [one_pow] at h
  have he := le_antisymm h (p.one 1)
  apply p.large
  exact ⟨0,z3 (1 : z4 n), fun j => by rw [he, one_pow, zero_mul, zero_add]⟩
theorem z240 (p : z22 X) {A : z4 n} (ha : z5 X A) :
    A = 1 ∨ z44 X A := by
  have lift {U W : z4 n} (h : U ≤ W) (hu : z44 X U) (hw : z5 X W) :
      z44 X W := by
    obtain ⟨k,hk⟩ := hu.2
    exact ⟨hw,k,hk.trans (z40 h k)⟩
  induction ha with
  | one => exact Or.inl rfl
  | atom g => exact Or.inr (z158 p g)
  | @join A B ha hb ia ib =>
    rcases ia with rfl | ia
    · rcases ib with rfl | ib
      · exact Or.inl (sup_idem _)
      exact Or.inr (lift le_sup_right ib (.join ha hb))
    exact Or.inr (lift le_sup_left ia (.join ha hb))
  | @mul A B ha hb ia ib =>
    rcases ia with rfl | ia
    · rwa [one_mul]
    exact Or.inr (lift (z105 A (z119 p.one hb)) ia (.mul ha hb))
theorem z167 : z10 X 0 := by simp [z10]
theorem z104 {L : z14 n} {A : z4 n} (ha : z44 X A) (hl : z10 X L) :
    z10 X (A ::ₘ L) := by
  intro B h
  rcases Multiset.mem_cons.mp h with rfl | h
  · exact ha
  exact hl _ h
theorem z247 {L : z14 n} {A : z4 n} (hl : z10 X (A ::ₘ L)) :
    z44 X A ∧ z10 X L :=
  ⟨hl _ (Multiset.mem_cons_self ..),fun _ h => hl _ (Multiset.mem_cons_of_mem h)⟩
structure z76 (X : H → z4 n) (R : z4 n → ℕ)
    (K E : Type) [Field K] [Field E] [Algebra K E] (P : z4 n → Submodule K E) : Prop where
  one : P 1 = 1
  mono : ∀ A B, z5 X A → z5 X B → A ≤ B → P A ≤ P B
  mul : ∀ A B, z5 X A → z5 X B → P (A * B) = P A * P B
  sup : ∀ A B, z5 X A → z5 X B → P (A ⊔ B) = P A ⊔ P B
  fin : Module.Finite K ↥(P (X 1))
  rank : ∀ A, z5 X A → z3 (P A) = R A
def z601 (X : H → z4 n) (R S : z4 n → ℕ) (B : z4 n) :=
  ∃ (K E : Type) (_ : Field K) (_ : Field E) (_ : Algebra K E)
    (P : z4 n → Submodule K E), z76 X S K E P ∧
    ∀ A, z5 X A → Nonempty (z160 (P B) (P A) (R A))
structure z35 (X : H → z4 n) (r : z171 n) : Prop where
  start : ∀ A, z5 X A → r 0 A = z3 A
  mono : ∀ {L}, z10 X L → ∀ {A B}, z5 X A → z5 X B → A ≤ B → r L A ≤ r L B
  zero : ∀ L j, r (1 ::ₘ L) (X 1 ^ j) = 0
  inv : ∀ {b : ℕ} (x : Fin b → H) (g : H) (j : ℕ),
    r (z25 fun i => X (g * x i)) (X g ^ j) = r (z25 (X ∘ x)) (X 1 ^ j)
  pos : ∀ {L B}, z10 X L → ¬ z24 X r L → z44 X B → 0 < r (B ::ₘ L) 1
  inc : ∀ {L B}, z10 X L → ¬ z24 X r L → z44 X B → ∀ j : ℕ,
    r L (B ^ j) + r (B ::ₘ L) (B ^ (j+1)) ≤ r L (B ^ (j+1))
  curve : ∀ {L B}, z10 X L → ¬ z24 X r L → z44 X B → z24 X r (B ::ₘ L) →
    z47 (fun j => r L (B ^ j)) (z42 X r (B ::ₘ L))
  cut : ∀ {L B}, z10 X L → ¬ z24 X r L → z44 X B → ¬ z24 X r (B ::ₘ L) →
    z601 X (r L) (r (B ::ₘ L)) B
variable {r : z171 n} {L : z14 n} {A B : z4 n}
theorem z571 (p : z22 X) (h : z35 X r) (hl : z10 X L)
    (ha : z5 X A) : Monotone (fun j : ℕ => r L (A ^ j)) :=
  fun _ _ hle => h.mono hl (z12 ha _) (z12 ha _) (z52 (z119 p.one ha) hle)
theorem z355 (p : z22 X) (h : z35 X r) (hl : z10 X L)
    (hs : z24 X r L) (ha : z5 X A) : r L A ≤ z42 X r L := by
  obtain ⟨k,hk⟩ := z140 (p.one 1) (p.cmp 1) ha
  exact (h.mono hl ha (z12 (.atom _) k) hk).trans
    (le_csSup hs (Set.mem_range_self k))
theorem z407 (h : z35 X r) (hl : z10 X L)
    (hs : z24 X r L) (ha : z44 X A) :
    ∃ j : ℕ, z42 X r L ≤ r L (A ^ j) := by
  obtain ⟨j,hj⟩ := Nat.sSup_mem (Set.range_nonempty _) hs
  obtain ⟨k,hk⟩ := ha.2
  refine ⟨k*j, ?_⟩
  erw [pow_mul A k j]
  exact (show z42 X r L = r L (X 1 ^ j) from hj.symm).le.trans
    (h.mono hl (z12 (.atom _) _) (z12 (z12 ha.1 _) _) (z40 hk _))
theorem z363 (h : z35 X r) (hl : z10 X L)
    (ha : z44 X A) {m : ℕ} (hm : ∀ j : ℕ, r L (A ^ j) ≤ m) : z24 X r L := by
  obtain ⟨k,hk⟩ := ha.2
  refine ⟨m, ?_⟩
  rintro _ ⟨j,rfl⟩
  have hu := hm (k*j)
  erw [pow_mul A k j] at hu
  exact (h.mono hl (z12 (.atom _) _) (z12 (z12 ha.1 _) _)
    (z40 hk _)).trans hu
theorem z226 (p : z22 X) (h : z35 X r) : ¬ z24 X r 0 := by
  rintro ⟨m,hm⟩
  apply p.large
  refine ⟨0,m,fun j => ?_⟩
  rw [zero_mul,zero_add,← h.start _ (z12 (.atom _) _)]
  exact hm (Set.mem_range_self j)
theorem z542 (p : z22 X) (h : z35 X r)
    (hl : z10 X L) (hu : ¬ z24 X r L) (ha : z44 X A) (hb : z44 X B)
    (hs : z24 X r (A ::ₘ L)) : z24 X r (B ::ₘ L) := by
  obtain ⟨e,he⟩ := h.curve hl hu ha hs
  obtain ⟨k,hk⟩ := z495 ha.2 (z140 (p.one 1) (p.cmp 1) hb.1)
  let d := z42 X r (A ::ₘ L)
  have up (j : ℕ) : r L (B ^ j) ≤ d*k*j + e := by
    rw [Nat.mul_assoc]
    apply le_trans _ (he (k*j)).2
    change r L (B^j) ≤ r L (A^(k*j))
    erw [pow_mul A k j]
    exact h.mono hl (z12 hb.1 _) (z12 (z12 ha.1 _) _) (z40 hk _)
  have hv := z104 hb hl
  apply z363 h hv hb (m := d*k)
  intro i
  apply z272 (fun j => r L (B ^ j)) _ e _ i up
  intro j hj
  exact (Nat.add_le_add_left (z571 p h hv hb.1 (hj.trans (Nat.le_succ _))) _).trans (h.inc hl hu hb j)
theorem z689 (p : z22 X) (h : z35 X r) :
    ∃ k : ℕ, ∃ L : z14 n, z10 X L ∧ L.card = k ∧ z24 X r L := by
  have hi : 0 < r 0 1 := by
    rw [h.start _ .one]
    have := z258 (K := ℚ) (E := z6 n)
    have hne : (1 : z4 n) ≠ ⊥ := by
      intro he
      have hz := Submodule.one_le.mp (le_refl (1 : z4 n))
      rw [he] at hz
      exact one_ne_zero hz
    exact (Module.finrank_pos_iff_of_free _ _).mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  suffices ∀ t : ℕ, ∀ L : z14 n, z10 X L → 0 < r L 1 → r L (X 1) ≤ t →
      ∃ k : ℕ, ∃ M : z14 n, z10 X M ∧ M.card = k ∧ z24 X r M from
    this _ 0 z167 hi le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro L hl hd ht
    by_cases hs : z24 X r L
    · exact ⟨_,L,hl,rfl,hs⟩
    have ha := z158 p 1
    have hr := h.inc hl hs ha 0
    erw [pow_zero (X 1), pow_one (X 1)] at hr
    exact ih _ (show r (X 1 ::ₘ L) (X 1) < t from by omega)
      _ (z104 ha hl) (h.pos hl hs ha) le_rfl
def z141 (X : H → z4 n) (r : z171 n) (b : ℕ) : Prop :=
  (∀ L : z14 n, z10 X L → L.card < b → ¬ z24 X r L) ∧
  (∀ L : z14 n, z10 X L → L.card = b → z24 X r L)
theorem mpAdd {M : z14 n} (hl : z10 X L) (hm : z10 X M) :
    z10 X (L + M) := by
  intro A ha
  rcases Multiset.mem_add.mp ha with ht | ht
  · exact hl _ ht
  exact hm _ ht
theorem z291 {L : z14 n} (h : L ≠ 0) : ∃ A M, L = A ::ₘ M := by
  induction L using Multiset.induction_on with
  | empty => exact (h rfl).elim
  | cons A M _ => exact ⟨A,M,rfl⟩
theorem mpSwap (p : z22 X) (h : z35 X r) (b : ℕ)
    (low : ∀ L : z14 n, z10 X L → L.card < b → ¬ z24 X r L)
    (M : z14 n) (hm : z10 X M) :
    ∀ (L U : z14 n), z10 X L → z10 X U → L.card = M.card →
      (L + U).card = b → z24 X r (L + U) → z24 X r (M + U) := by
  induction M using Multiset.induction_on with
  | empty =>
    intro L U _ _ hc _ hs
    have he := Multiset.card_eq_zero.mp (hc.trans Multiset.card_zero)
    rwa [he] at hs
  | @cons B M ih =>
    intro L U hl hu hc he hs
    obtain ⟨hb,hm'⟩ := z247 hm
    have hn : L ≠ 0 := by
      intro h0
      simp [h0] at hc
    obtain ⟨A,T,rfl⟩ := z291 hn
    obtain ⟨ha,ht⟩ := z247 hl
    rw [Multiset.cons_add, Multiset.card_cons] at he
    rw [Multiset.cons_add] at hs
    have hv := mpAdd ht hu
    have hw := z542 p h hv (low _ hv (by omega)) ha hb hs
    rw [Multiset.cons_add, ← Multiset.add_cons]
    apply ih hm' _ _ ht (z104 hb hu)
    · simpa using hc
    · rwa [Multiset.add_cons, Multiset.card_cons]
    · rwa [Multiset.add_cons]
theorem z480 (p : z22 X) (h : z35 X r) :
    ∃ b : ℕ, 0 < b ∧ z141 X r b := by
  classical
  let ex := z689 p h
  let b := Nat.find ex
  have low (M : z14 n) (hm : z10 X M) (hc : M.card < b) : ¬ z24 X r M :=
    fun hs => Nat.find_min ex hc ⟨M,hm,rfl,hs⟩
  have high : ∃ L : z14 n, z10 X L ∧ L.card = b ∧ z24 X r L := Nat.find_spec ex
  obtain ⟨L,hl,he,hs⟩ := high
  refine ⟨b,?_,low,?_⟩
  · by_contra! hz
    have he' : L = 0 := Multiset.card_eq_zero.mp (by omega)
    exact z226 p h (he' ▸ hs)
  intro M hm hc
  simpa using mpSwap p h b low M hm L 0 hl z167 (he.trans hc.symm) (by simpa) (by simpa)
theorem mpTwo (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) : 2 ≤ b := by
  have ha := z158 p 1
  have hb : b ≠ 0 := by
    intro hz
    exact z226 p h (hd.2 0 z167 (by simp [hz]))
  by_contra! hh
  have hs := hd.2 _ (z104 ha z167) (by simp; omega)
  obtain ⟨e,he⟩ := h.curve z167 (z226 p h) ha hs
  apply p.large
  refine ⟨z42 X r (X 1 ::ₘ (0 : z14 n)),e,fun j => ?_⟩
  rw [← h.start _ (z12 (.atom 1) _)]
  exact (he j).2
theorem mpPos (h : z35 X r) {b : ℕ} (hp : 0 < b) (hd : z141 X r b)
    (hl : z10 X L) (hc : L.card = b) : 0 < z42 X r L := by
  have hn : L ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨B,M,rfl⟩ := z291 hn
  obtain ⟨hb,hm⟩ := z247 hl
  have hlt : M.card < b := by rw [Multiset.card_cons] at hc; omega
  have he : r (B ::ₘ M) (X 1 ^ 0) ≤ z42 X r (B ::ₘ M) :=
    le_csSup (hd.2 _ hl hc) (Set.mem_range_self 0)
  erw [pow_zero (X 1)] at he
  exact lt_of_lt_of_le (h.pos hm (hd.1 M hm hlt) hb) he
theorem z330 (h : z35 X r) (L : z14 n) : z42 X r (1 ::ₘ L) = 0 := by
  unfold z42
  simp [h.zero]
theorem z375 (h : z35 X r) (hl : 1 ∈ L) : z42 X r L = 0 := by
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hl
  exact z330 h M
theorem z501 (p : z22 X) (h : z35 X r) {b : ℕ} (hd : z141 X r b)
    (hl : z10 X L) (hc : L.card + 1 = b) (ha : z5 X A) :
    z47 (fun j => r L (A ^ j)) (z42 X r (A ::ₘ L)) := by
  rcases z240 p ha with rfl | hg
  · rw [z330 h]
    refine ⟨r L 1,fun j => ?_⟩
    change 0*j ≤ r L ((1 : z4 n) ^ j) + r L 1 ∧ r L ((1 : z4 n) ^ j) ≤ 0*j+r L 1
    erw [one_pow (M := z4 n) j]
    simp
  exact h.curve hl (hd.1 _ hl (by omega)) hg
    (hd.2 _ (z104 hg hl) (by rwa [Multiset.card_cons]))
section
variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {P : z4 n → Submodule K E} {R : z4 n → ℕ}
theorem z329 (q : z76 X R K E P) (ha : z5 X A) (j : ℕ) :
    P (A ^ j) = P A ^ j := by
  induction j with
  | zero => erw [pow_zero (P A), pow_zero A, q.one]
  | succ j ih => erw [pow_succ (P A), pow_succ A, q.mul _ _ (z12 ha _) ha, ih]
theorem z89 (p : z22 X) (q : z76 X R K E P) (ha : z5 X A) :
    1 ≤ P A :=
  q.one.ge.trans (q.mono _ _ .one ha (z119 p.one ha))
theorem z172 (q : z76 X R K E P) (ha : z5 X A) (hb : z5 X B)
    (hl : z18 A B) : z18 (P A) (P B) := by
  obtain ⟨j,hj⟩ := hl
  exact ⟨j, (q.mono _ _ hb (z12 ha _) hj).trans_eq (z329 q ha _)⟩
theorem z117 (p : z22 X) (q : z76 X R K E P) (ha : z5 X A) :
    Module.Finite K ↥(P A) := by
  have := q.fin
  exact z75 (z172 q (.atom 1) ha (z140 (p.one 1) (p.cmp 1) ha))
theorem z567 (q : z76 X R K E P) (ha : z5 X A) :
    z5 (P ∘ X) (P A) := by
  induction ha with
  | one => rw [q.one]; exact .one
  | atom g => exact .atom g
  | join ha hb ia ib => rw [q.sup _ _ ha hb]; exact .join ia ib
  | mul ha hb ia ib => rw [q.mul _ _ ha hb]; exact .mul ia ib
theorem z152 (q : z76 X R K E P) (ha : z5 X A) (j : ℕ) :
    z3 (P A ^ j) = R (A ^ j) := by
  rw [← z329 q ha, q.rank _ (z12 ha _)]
theorem z150 (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) (hl : z10 X L) (hc : L.card + 1 = b)
    (q : z76 X (r L) K E P) (ha : z5 X A) :
    z47 (fun j => z3 (P A ^ j)) (z42 X r (A ::ₘ L)) := by
  simp only [z152 q ha]
  exact z501 p h hd hl hc ha
theorem z527 (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) (hl : z10 X L) (hc : L.card + 1 = b)
    (q : z76 X (r L) K E P) :
    z173 X (fun A => z42 X r (A ::ₘ L)) := by
  apply z625
  obtain ⟨e,he⟩ := z150 p h hd hl hc q (.atom 1)
  refine ⟨K,E,‹Field K›,‹Field E›,‹Algebra K E›,(fun g => P (X g)),P,z42 X r (X 1 ::ₘ L),e,q.fin,?_,?_,?_,
    fun _ ha => z567 q ha,q.mono,q.mul,?_,fun _ ha => z150 p h hd hl hc q ha⟩
  · exact fun g => z89 p q (.atom g)
  · exact fun g => z172 q (.atom 1) (.atom g) (p.cmp _ _)
  · exact fun j => (he j).2
  intro U hu
  rcases z240 p hu with rfl | hg
  · exact Or.inl q.one
  exact Or.inr (z172 q hu (.atom 1) hg.2)
theorem z460 (p : z22 X) (h : z35 X r)
    (hl : z10 X L) (hu : ¬ z24 X r L)
    (q : z76 X (r L) K E P) (ha : z44 X A) : ¬ (P A) ^ 2 ≤ P A := by
  intro hs
  have hle (j : ℕ) : (P A) ^ j ≤ P A := by
    induction j with
    | zero => rw [pow_zero]; exact z89 p q ha.1
    | succ j ih =>
      rw [pow_succ]
      rw [sq] at hs
      exact (z27 ih le_rfl).trans hs
  apply hu
  apply z363 h hl ha (m := z3 (P A))
  intro j
  have := z117 p q ha.1
  rw [← z152 q ha.1]
  exact Submodule.finrank_mono (hle j)
end
theorem mpVal (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) (hl : z10 X L) (hc : L.card + 1 = b) :
    z173 X (fun A => z42 X r (A ::ₘ L)) := by
  have hb := mpTwo p h hd
  have hn : L ≠ 0 := by rintro rfl; rw [Multiset.card_zero] at hc; omega
  obtain ⟨B,M,rfl⟩ := z291 hn
  obtain ⟨hg,hm⟩ := z247 hl
  rw [Multiset.card_cons] at hc
  obtain ⟨K,E,hK,hE,hKE,P,q,_⟩ :=
    h.cut hm (hd.1 M hm (by omega)) hg (hd.1 _ hl (by rw [Multiset.card_cons]; omega))
  exact z527 p h hd hl (by rw [Multiset.card_cons]; omega) q
theorem mpIneq (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) (hl : z10 X L) (hc : L.card + 2 = b)
    (ha : z44 X A) (hb : z44 X B) :
    z42 X r (A ::ₘ A ::ₘ L) * z42 X r (B ::ₘ B ::ₘ L) ≤
      z42 X r (A ::ₘ B ::ₘ L) ^ 2 := by
  have hA := z104 ha hl
  have hB := z104 hb hl
  have hU := hd.1 L hl (by omega)
  have hB' : (B ::ₘ L).card + 1 = b := by rw [Multiset.card_cons]; omega
  have hA' : (A ::ₘ L).card + 1 = b := by rw [Multiset.card_cons]; omega
  obtain ⟨K,E,hK,hE,hKE,P,q,jets⟩ := h.cut hl hU hb (hd.1 _ hB (by omega))
  apply z574
  refine ⟨K,E,hK,hE,hKE,P A,P B,(fun j => r L (A ^ j)),(fun j => r (A ::ₘ L) (A ^ j)),
    z89 p q ha.1,z89 p q hb.1,z117 p q ha.1,
    mpPos h (by omega) hd (z104 ha hB) (by rwa [Multiset.card_cons]),
    z172 q ha.1 hb.1 (z495 ha.2 (z140 (p.one 1) (p.cmp 1) hb.1)),
    z150 p h hd hB hB' q ha.1,z150 p h hd hB hB' q hb.1,
    mpPos h (by omega) hd (z104 ha hA) (by rwa [Multiset.card_cons]),
    z501 p h hd hA hA' ha.1,?_,?_⟩
  · intro i
    exact (Nat.add_le_add_left (z571 p h hA ha.1 (Nat.le_succ i)) _).trans (h.inc hl hU ha i)
  intro k
  rw [← z329 q ha.1]
  exact jets _ (z12 ha.1 _)
theorem z425 (p : z22 X) (h : z35 X r)
    (hl : z10 X L) (hu : ¬ z24 X r L) (ha : z44 X A)
    (hs : ¬ z24 X r (A ::ₘ L)) :
    r L A ≤ 2 * r (A ::ₘ L) A := by
  obtain ⟨K,E,hK,hE,hKE,P,q,jets⟩ := h.cut hl hu ha hs
  have := z117 p q ha.1
  obtain ⟨c⟩ := jets A ha.1
  rw [← q.rank A ha.1]
  exact z637 c (z89 p q ha.1) (z460 p h (z104 ha hl) hs q ha)
theorem mpSize (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) (ha : z44 X A) (j : ℕ) (hl : z10 X L)
    (ht : L ≠ 0) (hc : L.card + j = b) :
    r L A ≤ 2 ^ j * z42 X r (Multiset.replicate j A + L) := by
  induction j generalizing L with
  | zero =>
    simp only [Multiset.replicate_zero, zero_add, pow_zero, one_mul]
    exact z355 p h hl (hd.2 _ hl (by omega)) ha.1
  | succ j ih =>
    have hu := hd.1 _ hl (by omega)
    have hv := z104 ha hl
    have he : (A ::ₘ L).card + j = b := by rw [Multiset.card_cons]; omega
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨B,M,rfl⟩ := z291 ht
      obtain ⟨hb,hm⟩ := z247 hl
      have hu' := hd.1 _ hm (by rw [Multiset.card_cons] at hc; omega)
      obtain ⟨K,E,hK,hE,hKE,P,q,_⟩ := h.cut hm hu' hb hu
      have := z117 p q ha.1
      rw [← q.rank A ha.1]
      simp only [Multiset.replicate_succ,Multiset.replicate_zero,Multiset.cons_add,zero_add,
        pow_one]
      exact mjBase (z89 p q ha.1) (mpPos h (by omega) hd hv (by omega))
        (z150 p h hd hl (by omega) q ha.1)
    rw [Multiset.replicate_succ,Multiset.cons_add,← Multiset.add_cons,pow_succ',mul_assoc]
    exact (z425 p h hl hu ha (hd.1 _ hv (by omega))).trans
      (Nat.mul_le_mul_left _ (ih hv (by simp) he))
theorem z563 (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) (ha : z44 X A) :
    z3 A ≤ 2 ^ b * z42 X r (Multiset.replicate b A) := by
  have hb := mpTwo p h hd
  cases b with
  | zero => omega
  | succ j =>
    have hv := z104 ha z167
    have he : (A ::ₘ (0 : z14 n)).card + j = j+1 := by simp [add_comm]
    have hu := hd.1 _ hv (by omega)
    rw [← h.start _ ha.1,pow_succ',mul_assoc,Multiset.replicate_succ]
    apply (z425 p h z167 (z226 p h) ha hu).trans
    apply Nat.mul_le_mul_left
    have ht := mpSize p h hd ha j hv (by simp) he
    rw [Multiset.add_cons, add_zero] at ht
    exact ht
theorem z372 (p : z22 X) {L : z14 n}
    (hm : ∀ A ∈ L, z5 X A) (hz : ¬ z10 X L) : 1 ∈ L := by
  by_contra h1
  apply hz
  intro A hA
  exact (z240 p (hm A hA)).resolve_left (by rintro rfl; contradiction)
theorem z662 (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) (hl : ∀ A ∈ L, z5 X A) (hc : L.card + 1 = b) :
    z173 X (fun A => z42 X r (A ::ₘ L)) := by
  by_cases hv : z10 X L
  · exact mpVal p h hd hv hc
  have he (A : z4 n) : z42 X r (A ::ₘ L) = 0 :=
    z375 h (Multiset.mem_cons_of_mem (z372 p hl hv))
  constructor
  · intro U V _ _ _
    simp [he]
  · intro U V _ _
    simp [he]
theorem z614 (p : z22 X) (h : z35 X r) {b : ℕ}
    (hd : z141 X r b) (hl : ∀ A ∈ L, z5 X A) (hc : L.card + 2 = b)
    (ha : z5 X A) (hb : z5 X B) :
    z42 X r (A ::ₘ A ::ₘ L) * z42 X r (B ::ₘ B ::ₘ L) ≤
      z42 X r (A ::ₘ B ::ₘ L) ^ 2 := by
  rcases z240 p ha with rfl | ga
  · simp [z330 h]
  rcases z240 p hb with rfl | gb
  · simp [z330 h]
  by_cases hv : z10 X L
  · exact mpIneq p h hd hv hc ga gb
  have hz : 1 ∈ A ::ₘ A ::ₘ L :=
    Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (z372 p hl hv))
  rw [z375 h hz, zero_mul]
  exact Nat.zero_le _
theorem z144 {b : ℕ} (z : Fin b → z4 n) (hz : ∀ i, z44 X (z i)) :
    z10 X (z25 z) := by
  intro A hA
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hA
  exact hz i
theorem z279 {b : ℕ} (z : Fin b → z4 n) : (z25 z).card = b := by
  simp [z25]
theorem mpInv (p : z22 X) (h : z35 X r) {b : ℕ} (hd : z141 X r b)
    (g : H) (x : Fin b → H) :
    z42 X r (z25 fun i => X (g * x i)) = z42 X r (z25 (X ∘ x)) := by
  have hl := z144 (X ∘ x) (fun i => z158 p _)
  have hm := z144 (fun i => X (g * x i)) (fun i => z158 p _)
  have hs := hd.2 _ hl (z279 _)
  have ht := hd.2 _ hm (z279 _)
  apply le_antisymm
  · obtain ⟨j,hj⟩ := z407 h hm ht (z158 p g)
    rw [h.inv] at hj
    exact hj.trans (z355 p h hl hs (z12 (.atom _) _))
  obtain ⟨j,hj⟩ := z407 h hl hs (z158 p 1)
  rw [← h.inv x g] at hj
  exact hj.trans (z355 p h hm ht (z12 (.atom _) _))
theorem z317 {b : ℕ} (i : Fin b) (U : Multiset (Fin b)) (hi : i ∈ U)
    (z : Fin b → z4 n) (A : z4 n) (hu : U.Nodup) :
    U.map (Function.update z i A) = A ::ₘ (U.erase i).map z := by
  conv_lhs => rw [← Multiset.cons_erase hi]
  rw [Multiset.map_cons, Function.update_self]
  congr 1
  apply Multiset.map_congr rfl
  intro j hj
  have hn : j ≠ i := by
    rintro rfl
    have hh := hu
    rw [← Multiset.cons_erase hi,Multiset.nodup_cons] at hh
    exact hh.1 hj
  exact Function.update_of_ne hn _ _
theorem z299 {b : ℕ} (i j : Fin b) (hij : i ≠ j)
    (z : Fin b → z4 n) (A B : z4 n) :
    z25 (Function.update (Function.update z i A) j B) =
      A ::ₘ B ::ₘ ((Finset.univ.val.erase j).erase i).map z := by
  have hj : j ∈ (Finset.univ : Finset (Fin b)).val := by simp
  have hi : i ∈ (Finset.univ.val.erase j) :=
    (Multiset.mem_erase_of_ne hij).mpr (by simp)
  rw [z25, z317 j _ hj _ _ Finset.univ.nodup,
    z317 i _ hi _ _ (Finset.univ.nodup.erase _), Multiset.cons_swap]
theorem z588 {b : ℕ} {z : Fin b → z4 n} (hz : ∀ i, z5 X (z i))
    (U : Multiset (Fin b)) : ∀ A ∈ U.map z, z5 X A := by
  intro A ha
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
  exact hz i
theorem mpPerm {b : ℕ} (z : Fin b → z4 n) (σ : Equiv.Perm (Fin b)) :
    z25 (z ∘ σ) = z25 z := by
  have he : (Finset.univ : Finset (Fin b)).val.map σ = Finset.univ.val := by
    change (Finset.univ.map σ.toEmbedding).val = _
    rw [Finset.map_univ_equiv]
  rw [z25,z25,← Multiset.map_map,he]
theorem mpData (p : z22 X) (h : z35 X r) {b : ℕ} (hp : 0 < b)
    (hd : z141 X r b) :
    z216 X (fun z : Fin b → z4 n => z42 X r (z25 z)) := by
  constructor
  · exact fun x => mpPos h hp hd (z144 _ (fun i => z158 p (x i))) (z279 _)
  · intro σ z _
    rw [mpPerm]
  · exact mpInv p h hd
  · intro i z hz
    have hi : i ∈ (Finset.univ : Finset (Fin b)).val := by simp
    simp only [z25,z317 i _ hi _ _ Finset.univ.nodup]
    apply z662 p h hd (z588 hz _)
    have ht := z279 z
    unfold z25 at ht
    rw [← Multiset.cons_erase hi,Multiset.map_cons,Multiset.card_cons] at ht
    exact ht
  · intro i j hij z hz A B ha hb
    simp only [z299 i j hij]
    apply z614 p h hd (z588 hz _) _ ha hb
    have ht := z279 (Function.update (Function.update z i A) j B)
    rwa [z299 i j hij, Multiset.card_cons, Multiset.card_cons] at ht
  intro W hw hin
  have := p.fin
  refine ⟨z75 (z140 (p.one 1) (p.cmp 1) hw),?_⟩
  have hg : z44 X W := ⟨hw,1,by rwa [pow_one]⟩
  have he : z25 (fun _ : Fin b => W) = Multiset.replicate b W := by
    simp [z25, Multiset.map_const']
  rw [he]
  exact z563 p h hd hg
theorem z385 (ρ : H →* z33 n) (v : Finset (z6 n))
    (hv : z93 ρ v)
    (cut : z22 (mdX ρ v) → ∃ r, z35 (mdX ρ v) r) :
    ∃ (b : ℕ) (_ : 0 < b) (D : z53 b), z32 D ∧
      ∃ A : ℕ, ∀ (S : Set H) (M : ℕ), (∀ g ∈ S, z60 D g ≤ (M : ℝ)) →
        Fits ρ v S (A * M ^ b) := by
  by_cases hcurve : ∃ a e : ℕ, ∀ j : ℕ, z3 (mdX ρ v 1 ^ j) ≤ a*j+e
  · obtain ⟨a,e,h⟩ := hcurve
    exact z683 hv h
  have p : z22 (mdX ρ v) :=
    ⟨fun _ => le_sup_left,fun g h => z213 ρ v hv h g,z286 ρ v 1,hcurve⟩
  obtain ⟨r,h⟩ := cut p
  obtain ⟨b,hp,hd⟩ := z480 p h
  exact z667 hv hp (mpData p h hp hd)
end
section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t : ℕ}
abbrev z37 (K : Type) (t : ℕ) := Fin t → K
def mqD (D : K →+ K) (u : z37 K t) : z37 K t := fun i => D (u i)
def mqF (D : K →+ K) (V : z37 K t →ₗ[K] E) : ℕ → z37 K t → E
  | 0 => V
  | j+1 => fun u => mqF D V j (mqD D u)
def z29 (D : K →+ K) : Prop := ∀ a b, D (a*b) = a*D b + D a*b
def z212 (D : K →+ K) (V : z37 K t →ₗ[K] E) (j : ℕ) (u : z37 K t) :=
  ∀ i < j, mqF D V i u = 0
def MqDir (D : K →+ K) (V : z37 K t →ₗ[K] E) (x : E) :=
  ∃ S : z37 K t → z37 K t, (∀ u, S (mqD D u) = mqD D (S u)) ∧
    ∀ u, V u = 0 → V (S u) = x * V (mqD D u)
variable {D : K →+ K} {V : z37 K t →ₗ[K] E}
theorem mqAdd (D : K →+ K) (V : z37 K t →ₗ[K] E) (j : ℕ)
    (u v : z37 K t) : mqF D V j (u+v) = mqF D V j u + mqF D V j v := by
  induction j generalizing u v with
  | zero => exact map_add V u v
  | succ j ih =>
    have he : mqD D (u+v) = mqD D u + mqD D v := by ext i; exact map_add D _ _
    simp only [mqF,he,ih]
theorem mqZero (D : K →+ K) (V : z37 K t →ₗ[K] E) (j : ℕ) :
    mqF D V j 0 = 0 := by
  have h := mqAdd D V j 0 0
  rw [add_zero] at h
  exact (add_left_cancel (show mqF D V j 0 + mqF D V j 0 = mqF D V j 0 + 0 by
    rw [← h, add_zero]))
theorem z351 (h : z29 D) (V : z37 K t →ₗ[K] E) (j : ℕ)
    (a : K) (u : z37 K t) (hu : z212 D V j u) :
    mqF D V j (a • u) = a • mqF D V j u := by
  induction j generalizing a u with
  | zero => exact map_smul V a u
  | succ j ih =>
    have he : mqD D (a • u) = a • mqD D u + D a • u := by
      ext i
      exact h a (u i)
    have hn : z212 D V j (mqD D u) := fun i hi => hu (i+1) (by omega)
    have hm : z212 D V j u := fun i hi => hu i (by omega)
    change mqF D V j (mqD D (a • u)) = a • mqF D V j (mqD D u)
    rw [he, mqAdd, ih _ _ hn, ih _ _ hm, hu j (by omega), smul_zero, add_zero]
def z767 (h : z29 D) (V : z37 K t →ₗ[K] E) (j : ℕ) :
    Submodule K (z37 K t) where
  carrier := {u | z212 D V j u}
  zero_mem' := fun i _ => mqZero D V i
  add_mem' := by
    intro u v hu hv i hi
    rw [mqAdd,hu _ hi,hv _ hi,add_zero]
  smul_mem' := by
    intro a u hu i hi
    rw [z351 h _ _ _ _ (fun k hk => hu k (by omega)),hu i hi,smul_zero]
theorem z645 (h : z29 D) (V : z37 K t →ₗ[K] E) (j : ℕ) :
    ∃ F : z37 K t →ₗ[K] E, ∀ u, z212 D V j u → F u = mqF D V j u := by
  let W := z767 h V j
  let G : W →ₗ[K] E := {
    toFun := fun u => mqF D V j u.val
    map_add' := fun u v => mqAdd D V j _ _
    map_smul' := fun a u => z351 h V j _ _ u.property }
  obtain ⟨F,hF⟩ := LinearMap.exists_extend G
  exact ⟨F,fun u hu => DFunLike.congr_fun hF (⟨u,hu⟩ : W)⟩
theorem z496 {F : ℕ → z37 K t →ₗ[K] E}
    (hf : ∀ j u, z212 D V j u → F j u = mqF D V j u) (u : z37 K t)
    (j : ℕ) (hu : ∀ i < j, F i u = 0) : z212 D V j u := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    exact (hf i u (fun k hk => ih k hk (by omega))).symm.trans (hu i hi)
theorem mqDir {x : E} {S : z37 K t → z37 K t}
    (hs : ∀ u, S (mqD D u) = mqD D (S u))
    (hv : ∀ u, V u = 0 → V (S u) = x * V (mqD D u))
    (j : ℕ) (u : z37 K t) (hu : mqF D V j u = 0) :
    mqF D V j (S u) = x * mqF D V (j+1) u := by
  induction j generalizing u with
  | zero => exact hv _ hu
  | succ j ih =>
    change mqF D V j (mqD D (S u)) = _
    rw [← hs]
    exact ih _ hu
theorem z764 {F : ℕ → z37 K t →ₗ[K] E}
    (hf : ∀ j u, z212 D V j u → F j u = mqF D V j u) {x : E}
    (hx : MqDir D V x) (u : z37 K t) :
    ∃ w, ∀ j, (∀ i ≤ j, F i u = 0) → F j w = x * F (j+1) u := by
  obtain ⟨S,hs,hv⟩ := hx
  refine ⟨S u, fun j hj => ?_⟩
  have hu := z496 hf u (j+1) (fun i hi => hj i (by omega))
  have hw : z212 D V j (S u) := by
    intro i hi
    rw [mqDir hs hv i u (hu _ (by omega)), hu _ (by omega), mul_zero]
  rw [hf _ _ hw, hf _ _ hu, mqDir hs hv _ _ (hu _ (by omega))]
def z502 (u : z37 K t) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => u i ≠ 0).card
theorem mqSep (h : z29 D)
    (ht : ∀ u, mqD D u = 0 → V u = 0 → u = 0)
    (u : z37 K t) (hu : ∀ i, mqF D V i u = 0) : u = 0 := by
  classical
  suffices ∀ m : ℕ, ∀ v : z37 K t, z502 v = m → (∀ i, mqF D V i v = 0) → v = 0 from
    this _ u rfl hu
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro v hm hv
    by_contra hn
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! he
      exact hn (funext he)
    let w := (v i)⁻¹ • v
    have hw (j : ℕ) : mqF D V j w = 0 := by
      unfold w
      rw [z351 h _ _ _ _ (fun k _ => hv k),hv,smul_zero]
    have hw1 : w i = 1 := inv_mul_cancel₀ hi
    have h1 : D 1 = 0 := by
      have hh := h 1 1
      simp only [mul_one,one_mul] at hh
      exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← hh,add_zero])
    have hlt : z502 (mqD D w) < m := by
      rw [← hm]
      apply Finset.card_lt_card
      constructor
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => hj' ?_⟩
        simp [mqD,w,he]
      intro hh
      have hne := (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,hi⟩))).2
      exact hne (by rw [mqD,hw1,h1])
    have hzero := ih _ hlt _ rfl (fun j => hw (j+1))
    have he := ht w hzero (hw 0)
    rw [he] at hw1
    exact zero_ne_one hw1
theorem mqCut (h : z29 D) (B A : Submodule K E) (V : z37 K t →ₗ[K] E)
    (ha : LinearMap.range V ≤ A)
    (ht : ∀ u, mqD D u = 0 → V u = 0 → u = 0)
    (hb : B ≤ Submodule.span K {x | MqDir D V x}) :
    Nonempty (z160 B A t) := by
  choose F hf using z645 h V
  refine ⟨F,?_,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    rw [hf _ _ (fun _ hi => (Nat.not_lt_zero _ hi).elim)]
    exact ha ⟨u,rfl⟩
  · intro u hu
    exact mqSep h ht u (fun i => z496 hf u (i+1) (fun j _ => hu j) i (by omega))
  intro x hx u
  have hx' := hb hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact z764 hf hy u
  | zero => exact ⟨0,by simp⟩
  | add y z _ _ iy iz =>
    obtain ⟨v,hv⟩ := iy
    obtain ⟨w,hw⟩ := iz
    exact ⟨v+w,fun j hj => by rw [map_add,hv j hj,hw j hj,add_mul]⟩
  | smul a y _ iy =>
    obtain ⟨v,hv⟩ := iy
    exact ⟨a • v,fun j hj => by rw [map_smul,hv j hj,smul_mul_assoc]⟩
end
section
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
def z62 (F : Type) [Field F] [Algebra F E] (V : Submodule K E) :=
  Submodule.span F (V : Set E)
theorem z423 {V : Submodule K E} {J : Submodule F E} :
    z62 F V ≤ J ↔ V ≤ J.restrictScalars K :=
  Submodule.span_le
omit [Algebra K F] [IsScalarTower K F E] in
theorem z149 {V : Submodule K E} {x : E} (h : x ∈ V) :
    x ∈ z62 F V :=
  Submodule.subset_span h
theorem z230 (F : Type) [Field F] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
    (V : Submodule K E) [Module.Finite K V] :
    Module.Finite F ↥(z62 F V) ∧ z3 (z62 F V) ≤ z3 V := by
  let b := Module.finBasis K V
  let u : Fin (z3 V) → E := fun i => (b i).val
  have he : z62 F V = Submodule.span F (Set.range u) := by
    apply le_antisymm
    · apply z423.mpr
      intro x hx
      have hz := b.sum_repr (⟨x,hx⟩ : V)
      rw [← show (∑ i, b.repr ⟨x,hx⟩ i • u i) = x from by
        exact (map_sum V.subtype (fun i => b.repr ⟨x,hx⟩ i • b i) Finset.univ).symm.trans (congrArg V.subtype hz)]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (show u i ∈ Submodule.span F (Set.range u) from
        Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact z149 (b i).property
  rw [he]
  exact ⟨Module.Finite.span_of_finite _ (Set.finite_range u),
    by exact (finrank_range_le_card (R := F) u).trans_eq (Fintype.card_fin _)⟩
theorem z478 (f : F) (U V : Submodule K E) [Module.Finite K V]
    (hu : U ≤ V) (hf : ∀ x ∈ U, f • x ∈ V)
    (ht : ∀ (J : Submodule F E) (W : Submodule K (E ⧸ J)), Module.Finite K W →
      (∀ x ∈ W, f • x ∈ W) → W = ⊥) :
    z3 U + z3 (z62 F V) ≤ z3 V := by
  obtain ⟨C,hC⟩ := U.exists_isCompl
  let T := C ⊓ V
  have hd : Disjoint U T := hC.disjoint.mono_right inf_le_left
  have he : U ⊔ T = V := by
    apply le_antisymm (sup_le hu inf_le_right)
    intro x hx
    obtain ⟨u,hu',v,hv',rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ C by rw [hC.sup_eq_top]; trivial)
    exact Submodule.mem_sup.mpr ⟨u,hu',v,⟨hv',by simpa using V.sub_mem hx (hu hu')⟩,rfl⟩
  have ht' : T ≤ V := le_sup_right.trans he.le
  have := z124 ht'
  have := z124 hu
  let J := z62 F T
  let q := J.mkQ.restrictScalars K
  have hkill (x : E) (hx : x ∈ T) : q x = 0 :=
    (Submodule.Quotient.mk_eq_zero J).mpr (z149 hx)
  have hstable : ∀ y ∈ U.map q, f • y ∈ U.map q := by
    rintro _ ⟨x,hx,rfl⟩
    have hm := hf x hx
    rw [← he] at hm
    obtain ⟨u,hu',v,hv',he'⟩ := Submodule.mem_sup.mp hm
    refine ⟨u,hu',?_⟩
    have hq := congrArg q he'
    rw [map_add,hkill v hv',add_zero] at hq
    exact hq.trans (map_smul J.mkQ f x)
  have hz := ht J (U.map q) (by infer_instance) hstable
  have hle : z62 F V ≤ J := by
    apply z423.mpr
    rw [← he]
    apply sup_le _ (fun _ h => z149 h)
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero J).mp
    have hm : q x ∈ U.map q := ⟨x,hx,rfl⟩
    rw [hz] at hm
    exact hm
  obtain ⟨hJ,hJ'⟩ := z230 F T
  have hr := (Submodule.finrank_mono hle).trans hJ'
  have hk := Submodule.finrank_sup_add_finrank_inf_eq U T
  rw [he,hd.eq_bot,finrank_bot,add_zero] at hk
  exact (Nat.add_le_add_left hr _).trans_eq hk.symm
end
section
variable {K E : Type} [Field K] [Field E] [Algebra K E]
def z36 (f : E) (C : Submodule K E) : ℕ → Submodule K E
  | 0 => C
  | j+1 => C ⊔ z17 f (z36 f C j)
theorem msFin {C : Submodule K E} [Module.Finite K C] (f : E)
    (j : ℕ) : Module.Finite K ↥(z36 f C j) := by
  induction j with
  | zero => exact ‹Module.Finite K C›
  | succ j ih =>
    rw [z36]
    unfold z17
    infer_instance
theorem msRank {C : Submodule K E} [Module.Finite K C] {f : E} (hf : f ≠ 0)
    (j : ℕ) : z3 (z36 f C j) ≤ z3 C * (j+1) := by
  induction j with
  | zero => simp [z36]
  | succ j ih =>
    have := msFin (C := C) f j
    have hh := z182 C (z36 f C j) hf
    rw [z36,Nat.mul_succ (z3 C) (j+1)]
    change z3 (C ⊔ z17 f (z36 f C j)) ≤ _
    omega
theorem z246 (f : E) (C : Submodule K E) :
    Monotone (z36 f C) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j with
  | zero => exact le_sup_left
  | succ j ih =>
    change C ⊔ z17 f (z36 f C j) ≤ C ⊔ z17 f (z36 f C (j+1))
    exact sup_le_sup le_rfl (Submodule.map_mono ih)
theorem msNext {C U : Submodule K E} {f c : E} {j : ℕ}
    (h : z17 c U ≤ z36 f C j) :
    z17 c (U ⊔ z17 f U) ≤ z36 f C (j+1) := by
  rw [z17,Submodule.map_sup]
  apply sup_le (h.trans (z246 _ _ (Nat.le_succ _)))
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [z36]
  apply (show z17 f (z36 f C j) ≤ C ⊔ z17 f (z36 f C j) from le_sup_right)
  exact ⟨c*x,h ⟨x,hx,rfl⟩,mul_left_comm _ _ _⟩
def z308 (B : Submodule K E) (f : E) :=
  ∃ k : ℕ, ∀ j ≥ k, B ^ (j+1) ≤ B ^ j ⊔ z17 f (B ^ j)
def z359 (B : Submodule K E) (f : E) (d : ℕ) :=
  ∀ k : ℕ, ∃ (C : Submodule K E) (_ : Module.Finite K C) (c : E) (l : ℕ),
    c ≠ 0 ∧ z3 C ≤ d ∧ z17 c (B ^ k) ≤ z36 f C l
theorem z738 {B : Submodule K E} (hb : 1 ≤ B) {f : E} (hf : f ≠ 0)
    {d : ℕ} (hr : z308 B f) (hd : z359 B f d) :
    ∃ e : ℕ, ∀ j : ℕ, z3 (B ^ j) ≤ d*j + e := by
  obtain ⟨k,hk⟩ := hr
  obtain ⟨C,hC,c,l,hc,hn,hl⟩ := hd k
  have hu (j : ℕ) : z17 c (B ^ (k+j)) ≤ z36 f C (l+j) := by
    induction j with
    | zero => exact hl
    | succ j ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact (Submodule.map_mono (hk _ (Nat.le_add_right k j))).trans (msNext ih)
  refine ⟨d*(l+1),fun j => ?_⟩
  have he : z17 c (B ^ j) ≤ z36 f C (l+j) :=
    (Submodule.map_mono (z52 hb (Nat.le_add_left _ _))).trans (hu j)
  have := msFin (C := C) f (l+j)
  rw [← z128 hc]
  exact (((Submodule.finrank_mono he).trans (msRank hf _)).trans
    (Nat.mul_le_mul_right _ hn)).trans_eq (by ring)
end
theorem z690 {R S : ℕ → ℕ} {d : ℕ}
    (inc : ∀ i, R i + S (i+1) ≤ R (i+1)) (hm : Monotone S) (hd : ∃ j, d ≤ S j)
    (hu : ∃ e : ℕ, ∀ j, R j ≤ d*j+e) : z47 R d := by
  obtain ⟨j,hj⟩ := hd
  obtain ⟨e,he⟩ := hu
  refine ⟨d*j+e,fun k => ⟨?_,(he k).trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)⟩⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ]
    by_cases hk : j ≤ k+1
    · have := hj.trans (hm hk)
      have := inc k
      omega
    have hh := Nat.mul_le_mul_left d (show k+1 ≤ j by omega)
    rw [Nat.mul_succ] at hh
    omega
section
variable {n : ℕ} {X : H → z4 n} {r : z171 n} {B : z4 n} {L : z14 n}
def z243 {F E : Type} [Field F] [Field E] [Algebra F E]
    (B A : Submodule F E) (t : ℕ) :=
  ∃ (D : F →+ F) (V : z37 F t →ₗ[F] E), z29 D ∧ LinearMap.range V ≤ A ∧
    (∀ u, mqD D u = 0 → V u = 0 → u = 0) ∧ B ≤ Submodule.span F {x | MqDir D V x}
def z344 (X : H → z4 n) (R S : z4 n → ℕ) (B : z4 n) :=
  ∃ (K F E : Type) (_ : Field K) (_ : Field F) (_ : Field E)
    (_ : Algebra K F) (_ : Algebra F E) (_ : Algebra K E) (_ : IsScalarTower K F E)
    (U : z4 n → Submodule K E) (P : z4 n → Submodule F E) (f : F),
    z76 X R K E U ∧ z76 X S F E P ∧
    (∀ A, z5 X A → P A = z62 F (U A)) ∧
    (algebraMap F E f) ∈ U B ∧ f ≠ 0 ∧
    (∀ (J : Submodule F E) (W : Submodule K (E ⧸ J)), Module.Finite K W →
      (∀ x ∈ W, f • x ∈ W) → W = ⊥) ∧
    ((¬ ∀ j : ℕ, S (B ^ j) ≤ 1) → ∀ A, z5 X A → z243 (P B) (P A) (R A)) ∧
    (∀ d : ℕ, (∀ j : ℕ, S (B ^ j) ≤ d) →
      z308 (U B) (algebraMap F E f) ∧ z359 (U B) (algebraMap F E f) d)
end
section
variable {n : ℕ} {X : H → z4 n} {r : z171 n} {B : z4 n} {L : z14 n}
structure z252 (X : H → z4 n) (r : z171 n) : Prop where
  start : ∀ A, z5 X A → r 0 A = z3 A
  mono : ∀ {L}, z10 X L → ∀ {A B}, z5 X A → z5 X B → A ≤ B → r L A ≤ r L B
  zero : ∀ L j, r (1 ::ₘ L) (X 1 ^ j) = 0
  inv : ∀ {b : ℕ} (x : Fin b → H) (g : H) (j : ℕ),
    r (z25 fun i => X (g * x i)) (X g ^ j) = r (z25 (X ∘ x)) (X 1 ^ j)
  step : ∀ {L B}, z10 X L → ¬ z24 X r L → z44 X B →
    z344 X (r L) (r (B ::ₘ L)) B
theorem msInc (p : z22 X) {R S : z4 n → ℕ} (hb : z44 X B)
    (h : z344 X R S B) (j : ℕ) :
    R (B ^ j) + S (B ^ (j+1)) ≤ R (B ^ (j+1)) := by
  obtain ⟨K,F,E,hK,hF,hE,hKF,hFE,hKE,ht,U,P,f,q,q',he,hf,_,hi,_,_⟩ := h
  have := z117 p q hb.1
  have := z65 (U B) (j+1)
  have hmul : ∀ x ∈ U B ^ j, f • x ∈ U B ^ (j+1) := by
    intro x hx
    rw [Algebra.smul_def,pow_succ']
    exact Submodule.mul_mem_mul hf hx
  have hm := z478 f _ _ (z52 (z89 p q hb.1) (Nat.le_succ j)) hmul hi
  rw [← z152 q hb.1,← z152 q hb.1,← q'.rank _ (z12 hb.1 _),
    he _ (z12 hb.1 _),z329 q hb.1]
  exact hm
theorem z736 (p : z22 X) (h : z252 X r)
    (hl : z10 X L) (hu : ¬ z24 X r L) (hb : z44 X B)
    (hs : z24 X r (B ::ₘ L)) :
    z47 (fun j => r L (B ^ j)) (z42 X r (B ::ₘ L)) := by
  let d := z42 X r (B ::ₘ L)
  have hm := z104 hb hl
  have hstep := h.step hl hu hb
  apply z690 (S := fun j => r (B ::ₘ L) (B^j)) (msInc p hb hstep)
  · intro i j hij
    exact h.mono hm (z12 hb.1 _) (z12 hb.1 _)
      (z52 (z119 p.one hb.1) hij)
  · obtain ⟨k,hk⟩ := Nat.sSup_mem (Set.range_nonempty _) hs
    obtain ⟨l,hl'⟩ := hb.2
    refine ⟨l*k,?_⟩
    change d ≤ r (B ::ₘ L) (B ^ (l*k))
    erw [pow_mul B l k]
    exact (show d = r (B ::ₘ L) (X 1 ^ k) from hk.symm).le.trans
      (h.mono hm (z12 (.atom _) _) (z12 (z12 hb.1 _) _)
        (z40 hl' _))
  obtain ⟨K,F,E,hK,hF,hE,hKF,hFE,hKE,ht,U,P,f,q,q',he,hf,hf0,hi,hj,hc⟩ := hstep
  have hd (j : ℕ) : r (B ::ₘ L) (B ^ j) ≤ d := by
    obtain ⟨k,hk⟩ := z140 (p.one 1) (p.cmp 1) (z12 hb.1 j)
    exact (h.mono hm (z12 hb.1 _) (z12 (.atom _) _) hk).trans
      (le_csSup hs (Set.mem_range_self k))
  obtain ⟨hr,hclear⟩ := hc d hd
  obtain ⟨e,he'⟩ := z738 (z89 p q hb.1) ((map_ne_zero (algebraMap F E)).mpr hf0) hr hclear
  refine ⟨e,fun j => ?_⟩
  exact (z152 q hb.1 j).symm.le.trans (he' j)
theorem msCuts (p : z22 X) (h : z252 X r) : z35 X r := by
  refine ⟨h.start,h.mono,h.zero,h.inv,?_,?_,fun hl hu hb hs => z736 p h hl hu hb hs,?_⟩
  · intro L B hl hu hb
    obtain ⟨K,F,E,hK,hF,hE,hKF,hFE,hKE,ht,U,P,f,q,q',_⟩ := h.step hl hu hb
    rw [← q'.rank _ .one,q'.one]
    have := z258 (K := F) (E := E)
    apply (Module.finrank_pos_iff_of_free _ _).mpr
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro he
    have hh := Submodule.one_le.mp (le_refl (1 : Submodule F E))
    rw [he] at hh
    exact one_ne_zero hh
  · intro L B hl hu hb
    exact msInc p hb (h.step hl hu hb)
  intro L B hl hu hb hbig
  have hn : ¬ ∀ j : ℕ, r (B ::ₘ L) (B ^ j) ≤ 1 := by
    intro hbd
    apply hbig
    obtain ⟨k,hk⟩ := hb.2
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    have hh := hbd (k*j)
    erw [pow_mul B k j] at hh
    exact (h.mono (z104 hb hl) (z12 (.atom 1) _)
      (z12 (z12 hb.1 _) _) (z40 hk j)).trans hh
  obtain ⟨K,F,E,hK,hF,hE,hKF,hFE,hKE,ht,U,P,f,q,q',_,_,_,_,hjet,_⟩ := h.step hl hu hb
  refine ⟨F,E,hF,hE,hFE,P,q',fun A ha => ?_⟩
  obtain ⟨D,V,hD,ha',ht',hb'⟩ := hjet hn A ha
  exact mqCut hD _ _ V ha' ht' hb'
end
section
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
def z74 (f : E) (C : Submodule K E) (x : E) :=
  ∃ j, x ∈ z36 f C j
def z125 (f : E) (C : Submodule K E) (x : E) :=
  ∃ c : E, c ≠ 0 ∧ z74 f (1 : Submodule K E) c ∧ z74 f C (c*x)
theorem mtMem {C : Submodule K E} {x : E} (f : E) (hx : x ∈ C) :
    z74 f C x := ⟨0,hx⟩
theorem mtAdd {C : Submodule K E} {f x y : E}
    (hx : z74 f C x) (hy : z74 f C y) : z74 f C (x+y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i+j,Submodule.add_mem _ (z246 f C (Nat.le_add_right _ _) hi)
    (z246 f C (Nat.le_add_left _ _) hj)⟩
theorem z628 {C : Submodule K E} {f x : E}
    (hx : z74 f C x) : z74 f C (f*x) := by
  obtain ⟨j,hj⟩ := hx
  exact ⟨j+1,show f*x ∈ C ⊔ z17 f (z36 f C j) from
    (show z17 f (z36 f C j) ≤ _ from le_sup_right) ⟨x,hj,rfl⟩⟩
theorem z208 {C : Submodule K E} {f x y : E}
    (hx : z74 f (1 : Submodule K E) x) (hy : z74 f C y) :
    z74 f C (x*y) := by
  have h1 (a : E) (ha : a ∈ (1 : Submodule K E)) : z74 f C (a*y) := by
    rw [Submodule.one_eq_span] at ha
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [smul_mul_assoc,one_mul]
    obtain ⟨j,hj⟩ := hy
    exact ⟨j,Submodule.smul_mem _ _ hj⟩
  obtain ⟨j,hj⟩ := hx
  induction j generalizing x with
  | zero => exact h1 x hj
  | succ j ih =>
    rw [z36] at hj
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hj
    change z74 f C ((a+f*b)*y)
    rw [add_mul,mul_assoc]
    exact mtAdd (h1 a ha) (z628 (ih hb))
theorem z573 {C : Submodule K E} {f x y : E}
    (hx : z125 f C x) (hy : z125 f C y) : z125 f C (x+y) := by
  obtain ⟨a,ha,hp,hx'⟩ := hx
  obtain ⟨b,hb,hq,hy'⟩ := hy
  exact ⟨a*b,mul_ne_zero ha hb,z208 hp hq,by
    rw [show a*b*(x+y) = b*(a*x)+a*(b*y) by ring]
    exact mtAdd (z208 hq hx') (z208 hp hy')⟩
theorem z629 {C : Submodule K E} {f x y : E}
    (hx : z125 f (1 : Submodule K E) x) (hy : z125 f C y) :
    z125 f C (x*y) := by
  obtain ⟨a,ha,hp,hx'⟩ := hx
  obtain ⟨b,hb,hq,hy'⟩ := hy
  exact ⟨a*b,mul_ne_zero ha hb,z208 hp hq,by
    rw [mul_mul_mul_comm]
    exact z208 hx' hy'⟩
theorem z367 {C : Submodule K E} {f x : E}
    (hx : x ∈ C) : z125 f C x :=
  ⟨1,one_ne_zero,mtMem f (Submodule.one_le.mp le_rfl),by rw [one_mul]; exact mtMem f hx⟩
end
section
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
theorem z368 {C : Submodule K E} {f x y : E} {i j : ℕ}
    (hx : x ∈ z36 f (1 : Submodule K E) i) (hy : y ∈ z36 f C j) :
    x*y ∈ z36 f C (j+i) := by
  have h1 (a : E) (ha : a ∈ (1 : Submodule K E)) : a*y ∈ z36 f C j := by
    rw [Submodule.one_eq_span] at ha
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [smul_mul_assoc,one_mul]
    exact Submodule.smul_mem _ _ hy
  induction i generalizing x with
  | zero => exact h1 x hx
  | succ i ih =>
    rw [z36] at hx
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    change (a+f*b)*y ∈ _
    rw [add_mul,mul_assoc]
    apply Submodule.add_mem _ (z246 f C (Nat.le_add_right _ _) (h1 a ha))
    rw [← Nat.add_assoc,z36]
    exact (show z17 f (z36 f C (j+i)) ≤ C ⊔ z17 f (z36 f C (j+i))
      from le_sup_right) ⟨b*y,ih hb,rfl⟩
theorem z651 {C : Submodule K E} {f : E} (U : Submodule K E) (hg : U.FG)
    (h : ∀ x ∈ U, z125 f C x) :
    ∃ c : E, c ≠ 0 ∧ z74 f (1 : Submodule K E) c ∧ ∃ j, z17 c U ≤ z36 f C j := by
  induction U,hg using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨a,ha,hp,j,hj⟩ := h x (Submodule.mem_span_singleton_self x)
    refine ⟨a,ha,hp,j,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hy
    change a*(k • x) ∈ _
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hj
  | sup U V _ _ iu iv =>
    obtain ⟨a,ha,⟨k,hk⟩,i,hi⟩ := iu (fun x hx => h _ (Submodule.mem_sup_left hx))
    obtain ⟨b,hb,⟨l,hl⟩,j,hj⟩ := iv (fun x hx => h _ (Submodule.mem_sup_right hx))
    refine ⟨a*b,mul_ne_zero ha hb,z208 ⟨_,hk⟩ ⟨_,hl⟩,(i+l)+(j+k),?_⟩
    rw [z17,Submodule.map_sup]
    apply sup_le
    · rintro _ ⟨x,hx,rfl⟩
      change a*b*x ∈ _
      rw [mul_comm a b,mul_assoc]
      exact z246 _ _ (Nat.le_add_right _ _)
        (z368 hl (hi (show a*x ∈ z17 a U from ⟨x,hx,rfl⟩)))
    rintro _ ⟨x,hx,rfl⟩
    change a*b*x ∈ _
    rw [mul_assoc]
    exact z246 _ _ (Nat.le_add_left _ _)
      (z368 hk (hj (show b*x ∈ z17 b V from ⟨x,hx,rfl⟩)))
theorem z758 (K : Type) [Field K] [Algebra K E] (J : Submodule F E)
    [Module.Finite F J] :
    ∃ C : Submodule K E, Module.Finite K C ∧ z3 C ≤ z3 J ∧
      J ≤ z62 F C := by
  let b := Module.finBasis F J
  let u : Fin (z3 J) → E := fun i => (b i).val
  refine ⟨Submodule.span K (Set.range u),Module.Finite.span_of_finite _ (Set.finite_range u),
    (finrank_range_le_card (R := K) u).trans_eq (Fintype.card_fin _),?_⟩
  intro x hx
  have hz := b.sum_repr (⟨x,hx⟩ : J)
  rw [← show (∑ i, b.repr ⟨x,hx⟩ i • u i) = x from by
    exact (map_sum J.subtype (fun i => b.repr ⟨x,hx⟩ i • b i) Finset.univ).symm.trans
      (congrArg J.subtype hz)]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact Submodule.subset_span (Set.mem_range_self i)
theorem z742 {B : Submodule K E} [Module.Finite K B] {d : ℕ} (f : E)
    (hc : ∀ z : F, z125 f (1 : Submodule K E) (algebraMap F E z))
    (hd : ∀ j : ℕ, z3 (z62 F (B ^ j)) ≤ d) : z359 B f d := by
  intro k
  have := z65 B k
  have := (z230 F (B ^ k)).1
  obtain ⟨C,hC,hr,hl⟩ := z758 K (z62 F (B ^ k))
  have hf (x : E) (hx : x ∈ B ^ k) : z125 f C x := by
    have hs := hl (z149 hx)
    clear hx
    induction hs using Submodule.span_induction with
    | mem y hy => exact z367 hy
    | zero => exact z367 (zero_mem _)
    | add _ _ _ _ ih jh => exact z573 ih jh
    | smul a y _ ih =>
      rw [Algebra.smul_def]
      exact z629 (hc a) ih
  obtain ⟨c,hc',_,j,hj⟩ :=
    z651 (B ^ k) (Module.Finite.iff_fg.mp (z65 B k)) hf
  exact ⟨C,hC,c,j,hc',hr.trans (hd _),hj⟩
end
section
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
theorem z639 {f : F} (ht : Transcendental K f) (J : Submodule F E)
    (W : Submodule K (E ⧸ J)) (hf : Module.Finite K W)
    (hw : ∀ x ∈ W, f • x ∈ W) : W = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra hn
  let v := (LinearMap.toSpanSingleton F (E ⧸ J) x).restrictScalars K
  have hi : Function.Injective v := smul_left_injective F hn
  let u := v.comp (Polynomial.aeval f).toLinearMap
  have hu : Function.Injective u := hi.comp (transcendental_iff_injective.mp ht)
  have hp (p : Polynomial K) : u p ∈ W := by
    change (Polynomial.aeval f p) • x ∈ W
    induction p using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.aeval_C, IsScalarTower.algebraMap_smul]
      exact W.smul_mem a hx
    | add p q hp hq => rw [map_add,add_smul]; exact W.add_mem hp hq
    | monomial n a hp =>
      rw [pow_succ,← mul_assoc,map_mul, Polynomial.aeval_X,mul_comm,mul_smul]
      exact hw _ hp
  let g := u.codRestrict W hp
  have hg : Function.Injective g := fun _ _ he => hu (congrArg Subtype.val he)
  have := Module.Finite.of_injective g hg
  have : Finite ℕ := (Polynomial.basisMonomials K).linearIndependent.finite
  exact not_finite ℕ
end
section
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
def z126 (K : Type) [Field K] [Algebra K E] (δ : E →+ E) : Prop :=
  ∀ a : K, ∃ b : K, δ (algebraMap K E a) = algebraMap K E b
def z349 (K : Type) [Field K] [Algebra K F] (D : F →+ F) : Prop :=
  ∀ a, D a = 0 → ∃ b : K, algebraMap K F b = a
def z449 (D : F →+ F) (δ : E →+ E) (x : E) : Prop :=
  ∃ S : F →+ F, (∀ a, S (D a) = D (S a)) ∧
    ∀ a, δ (algebraMap F E a) = x * algebraMap F E (D a) - algebraMap F E (S a)
def z443 (F : Type) [Field F] [Algebra F E] {t : ℕ} (u : Fin t → E) :
    z37 F t →ₗ[F] E where
  toFun v := ∑ i, v i • u i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [smul_smul, Finset.smul_sum]
theorem muSep {t : ℕ} (u : Fin t → E) (hu : LinearIndependent K u)
    {D : F →+ F} (hd : z349 K D)
    (v : z37 F t) (hv : mqD D v = 0) (hz : z443 F u v = 0) : v = 0 := by
  choose a ha using fun i => hd (v i) (congrFun hv i)
  have hsum : ∑ i, a i • u i = 0 := by
    change ∑ i, v i • u i = 0 at hz
    simpa only [← ha,IsScalarTower.algebraMap_smul] using hz
  funext i
  rw [← ha,Fintype.linearIndependent_iff.mp hu a hsum i,map_zero]
  rfl
theorem muDir {t : ℕ} (u : Fin t → E)
    {D : F →+ F} {δ : E →+ E} {x : E}
    (h : z29 δ) (hs : z449 D δ x) (hu : ∀ i, δ (u i) = 0) :
    MqDir D (z443 F u) x := by
  obtain ⟨S,hcom,hδ⟩ := hs
  refine ⟨(fun v => fun i => S (v i)), fun v => funext (fun i => hcom (v i)),?_⟩
  intro v hv
  change ∑ i, v i • u i = 0 at hv
  have he := congrArg δ hv
  rw [map_sum,map_zero] at he
  change ∑ i, S (v i) • u i = x * ∑ i, D (v i) • u i
  have hz (i : Fin t) : δ (v i • u i) = x * (D (v i) • u i) - S (v i) • u i := by
    simp only [Algebra.smul_def,h _ _,hδ,hu,mul_zero,zero_add,sub_mul,mul_assoc]
  simp only [hz,Finset.sum_sub_distrib,← Finset.mul_sum] at he
  exact (sub_eq_zero.mp he).symm
theorem z360 {t : ℕ} (u : Fin t → E)
    {B A : Submodule F E} (hu : LinearIndependent K u) (ha : ∀ i, u i ∈ A)
    {D : F →+ F} (hD : z29 D) (hd : z349 K D)
    (hb : B ≤ Submodule.span F {x | ∃ δ : E →+ E, z29 δ ∧ z449 D δ x ∧
      ∀ i, δ (u i) = 0}) :
    z243 B A t := by
  refine ⟨D,z443 F u,hD,?_,muSep u hu hd,hb.trans (Submodule.span_mono ?_)⟩
  · rintro _ ⟨v,rfl⟩
    change ∑ i, v i • u i ∈ A
    exact Submodule.sum_mem A (fun i _ => A.smul_mem (v i) (ha i))
  rintro x ⟨δ,hδ,hs,hz⟩
  exact muDir u hδ hs hz
theorem z319 {D : F →+ F} (h : z29 D) : D 1 = 0 := by
  have hh := h 1 1
  simp only [mul_one,one_mul] at hh
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← hh,add_zero])
theorem z493 {D : F →+ F} (h : z29 D) {f : F} (hf : D f = 1)
    (hc : ∀ a : K, D (algebraMap K F a) = 0) (p : Polynomial K) :
    D (Polynomial.aeval f p) = Polynomial.aeval f (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => simp [hc]
  | add p q hp hq => simp [hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,h,ih]
    conv_rhs => rw [Polynomial.derivative_mul]
    simp only [map_add,map_mul,Polynomial.derivative_X,Polynomial.aeval_X,hf,mul_one]
    ring
theorem z762 {D : F →+ F} (h : z29 D) {f : F} (hf : D f = 1)
    [CharZero K] (ht : Transcendental K f)
    (hc : ∀ a : K, D (algebraMap K F a) = 0)
    (hgen : ∀ y : F, ∃ p q : Polynomial K, q ≠ 0 ∧
      y * Polynomial.aeval f q = Polynomial.aeval f p) : z349 K D := by
  intro y hy
  have aux (q : Polynomial K) (hq : q ≠ 0) (p : Polynomial K)
      (he : y * Polynomial.aeval f q = Polynomial.aeval f p) :
      ∃ a : K, algebraMap K F a = y := by
    induction q using WellFounded.induction (measure (Polynomial.natDegree (R := K))).wf
        generalizing p with
    | h q ih =>
      have hde := congrArg D he
      rw [h,hy,zero_mul,add_zero,z493 h hf hc,z493 h hf hc] at hde
      by_cases hn : q.natDegree = 0
      · have hq' := Polynomial.derivative_eq_zero.mpr hn
        rw [hq',map_zero,mul_zero] at hde
        have hp' : Polynomial.derivative p = 0 := (transcendental_iff_injective.mp ht)
          (hde.symm.trans (map_zero _).symm)
        have hz : q.coeff 0 ≠ 0 := by
          intro heq
          apply hq
          exact (Polynomial.eq_C_of_derivative_eq_zero hq').trans (by rw [heq,map_zero])
        rw [Polynomial.eq_C_of_derivative_eq_zero hq',Polynomial.eq_C_of_derivative_eq_zero hp',
          Polynomial.aeval_C,Polynomial.aeval_C] at he
        exact ⟨p.coeff 0 / q.coeff 0,by rw [map_div₀,div_eq_iff ((map_ne_zero _).mpr hz)]; exact he.symm⟩
      exact ih _ (Polynomial.natDegree_derivative_lt hn)
        (mt Polynomial.derivative_eq_zero.mp hn) _ hde
  obtain ⟨p,q,hq,he⟩ := hgen y
  exact aux q hq p he
end
section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {B : Submodule K E} {f x : E}
def z221 (B : Submodule K E) (δ : E →+ E) : Prop :=
  ∀ j : ℕ, ∀ x ∈ B ^ j, δ x ∈ B ^ j
def z106 (B : Submodule K E) (f : E) (m : ℕ) :=
  B^m ⊔ z17 f (B^m)
theorem mvMul {u : E} {j m : ℕ} (hu : u ∈ B ^ j) (hx : x ∈ B ^ m) :
    u*x ∈ B ^ (j+m) := by
  rw [pow_add]; exact Submodule.mul_mem_mul hu hx
theorem mvPow {δ : E →+ E} (h : z29 δ) (hf : δ f = x) (k : ℕ) :
    δ (f^(k+1)) = (↑(k+1) : E) * f^k * x := by
  induction k with
  | zero => simp [hf]
  | succ k ih =>
    rw [pow_succ _ (k+1),h,hf,ih,pow_succ]
    push_cast
    ring
theorem z682 [CharZero K] {δ : E →+ E} (h : z29 δ)
    (hf : δ f = x) (hs : z221 B δ) (hf' : f ∈ B) (hx : x ∈ B)
    (m k l : ℕ) (he : k+l=m+1) {u : E} (hu : u ∈ B ^ l)
    (hl : f^k*u ∈ B^m) : x^k*u ∈ z106 B f m := by
  induction k generalizing l u with
  | zero =>
    rw [pow_zero,one_mul] at hl ⊢
    exact (show B^m ≤ z106 B f m from le_sup_left) hl
  | succ k ih =>
    let w := (↑(k+1) : K) • (x*u) + f*δ u
    have hw : w ∈ B^(l+1) := by
      rw [pow_succ']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mul_mem_mul hx hu))
        (Submodule.mul_mem_mul hf' (hs l u hu))
    have hd : f^k*w ∈ B^m := by
      have heq : f^k*w = δ (f^(k+1)*u) := by
        unfold w
        rw [h,mvPow h hf,Algebra.smul_def,pow_succ]
        push_cast
        ring
      rw [heq]
      exact hs m _ hl
    have hb := ih (l+1) (by omega) hw hd
    have ht : f * (x^k*δ u) ∈ z106 B f m := by
      have hm : x^k*δ u ∈ B^m := by
        rw [show m = k+l by omega]
        exact mvMul (B.pow_mem_pow hx k) (hs _ _ hu)
      exact (show z17 f (B^m) ≤ z106 B f m from le_sup_right) ⟨_,hm,rfl⟩
    have heq : x^k*w - f*(x^k*δ u) = (↑(k+1) : K) • (x^(k+1)*u) := by
      unfold w
      rw [Algebra.smul_def,Algebra.smul_def,pow_succ]
      ring
    have hv := Submodule.sub_mem _ hb ht
    rw [heq] at hv
    exact (Submodule.smul_mem_iff _ (by exact_mod_cast Nat.succ_ne_zero k)).mp hv
end
section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {B : Submodule K E} {f x : E}
theorem mvLead (hb : 1 ≤ B) (hf : f ∈ B) (hx : x ∈ B) {c : E}
    (hc : z74 f (1 : Submodule K E) c) (i : ℕ) :
    ∃ (d : ℕ) (a : K), (c ≠ 0 → a ≠ 0) ∧
      c*x^(i+1) - a • (f^d*x^(i+1)) ∈ B^(i+d) := by
  obtain ⟨j,hj⟩ := hc
  induction j generalizing c with
  | zero =>
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp (show c ∈ (1 : Submodule K E) from hj)
    exact ⟨0,a,fun h => (map_ne_zero _).mp h,by simp [Algebra.smul_def]⟩
  | succ j ih =>
    rw [z36] at hj
    obtain ⟨z,hz,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hj
    obtain ⟨b,rfl⟩ := Submodule.mem_one.mp hz
    change ∃ d a, (algebraMap K E b + f*v ≠ 0 → a ≠ 0) ∧
      (algebraMap K E b + f*v)*x^(i+1) - (a : K) • (f^d*x^(i+1)) ∈ B^(i+d)
    by_cases hv0 : v = 0
    · subst v
      rw [mul_zero,add_zero]
      exact ⟨0,b,fun h => (map_ne_zero _).mp h,by simp [Algebra.smul_def]⟩
    obtain ⟨d,a,ha,he⟩ := ih hv
    refine ⟨d+1,a,fun _ => ha hv0,?_⟩
    have hl : b • x^(i+1) ∈ B^(i+(d+1)) :=
      (B^(i+(d+1))).smul_mem b (z52 hb (by omega : i+1 ≤ i+(d+1)) (B.pow_mem_pow hx _))
    have hr : f*(v*x^(i+1) - a • (f^d*x^(i+1))) ∈ B^(i+(d+1)) := by
      rw [← Nat.add_assoc,pow_succ']
      exact Submodule.mul_mem_mul hf he
    convert Submodule.add_mem _ hl hr using 1
    simp only [Algebra.smul_def,pow_succ f]
    ring
theorem z754 (hb : 1 ≤ B) (hf : f ∈ B) (hx : x ∈ B)
    (c : E) (a : K) (i d j k : ℕ)
    (hl : c*x^(i+1) - a • (f^d*x^(i+1)) ∈ B^(i+d))
    (h : i+d < j+k ∨ (i+d = j+k ∧ i < j)) :
    c*x^(i+1) ∈ B^(j+k) ⊔ z17 (f^(k+1)) (B^j) := by
  let T := B^(j+k) ⊔ z17 (f^(k+1)) (B^j)
  have hle : B^(j+k) ≤ T := le_sup_left
  have hl' := hle (z52 hb (by omega : i+d ≤ j+k) hl)
  have hm : f^d*x^(i+1) ∈ T := by
    rcases h with hu | ⟨he,hi⟩
    · exact hle (z52 hb (by omega : d+(i+1) ≤ j+k)
        (mvMul (B.pow_mem_pow hf _) (B.pow_mem_pow hx _)))
    have hh : f^(d-(k+1))*x^(i+1) ∈ B^j := by
      rw [show j = d-(k+1)+(i+1) by omega]
      exact mvMul (B.pow_mem_pow hf _) (B.pow_mem_pow hx _)
    apply (show z17 (f^(k+1)) (B^j) ≤ T from le_sup_right)
    refine ⟨_,hh,?_⟩
    change f^(k+1)*(f^(d-(k+1))*x^(i+1)) = _
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : k+1 ≤ d)]
  simpa only [sub_add_cancel] using T.add_mem hl' (T.smul_mem a hm)
theorem mvPick {t : ℕ} (s : Finset (Fin t)) (hs : s.Nonempty) (d : Fin t → ℕ) :
    ∃ j ∈ s, ∀ i ∈ s, i ≠ j →
      i.val+d i < j.val+d j ∨ (i.val+d i = j.val+d j ∧ i.val < j.val) := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s (fun i => i.val+d i) hs
  let T := s.filter (fun i => i.val+d i = a.val+d a)
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image T Fin.val
    (show T.Nonempty from ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩)
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
  refine ⟨j,h1,fun i hi hn => ?_⟩
  have hu : i.val+d i ≤ a.val+d a := hmax i hi
  rcases lt_or_eq_of_le hu with h | h
  · exact Or.inl (by omega)
  have hle := hj' i (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact Or.inr ⟨h.trans h2.symm,lt_of_le_of_ne hle (fun h => hn (Fin.ext h))⟩
end
section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {B : Submodule K E} {f x : E}
theorem z593 [CharZero K] {δ : E →+ E} (h : z29 δ) (hf : δ f = x)
    (hs : z221 B δ) (hf' : f ∈ B) (hx : x ∈ B)
    (j k : ℕ) {a : K} (ha : a ≠ 0)
    (hr : a • (f^k*x^(j+1)) ∈ B^(j+k) ⊔ z17 (f^(k+1)) (B^j)) :
    x^((j+k)+1) ∈ z106 B f (j+k) := by
  obtain ⟨b,hb,_,⟨v,hv,rfl⟩,he⟩ := Submodule.mem_sup.mp hr
  change b + f^(k+1)*v = _ at he
  have hw : a • x^(j+1) - f*v ∈ B^(j+1) := by
    apply Submodule.sub_mem _ (Submodule.smul_mem _ _ (B.pow_mem_pow hx _))
    rw [pow_succ']
    exact Submodule.mul_mem_mul hf' hv
  have hl : f^k*(a • x^(j+1)-f*v) ∈ B^(j+k) := by
    rw [mul_sub,mul_smul_comm,← he,← mul_assoc (f^k),← pow_succ,add_sub_cancel_right]
    exact hb
  have hd := z682 h hf hs hf' hx (j+k) k (j+1) (by omega) hw hl
  have ht : f*(x^k*v) ∈ z106 B f (j+k) := by
    have hm : x^k*v ∈ B^(j+k) := by rw [add_comm]; exact mvMul (B.pow_mem_pow hx _) hv
    exact (show z17 f (B^(j+k)) ≤ z106 B f (j+k) from le_sup_right) ⟨_,hm,rfl⟩
  rw [mul_sub,mul_left_comm (x^k) f,mul_smul_comm,← pow_add,show k+(j+1)=j+k+1 by omega] at hd
  exact (Submodule.smul_mem_iff _ ha).mp
    (by simpa using Submodule.add_mem _ hd ht)
set_option maxHeartbeats 600000 in
theorem z552 [CharZero K] {δ : E →+ E} (h : z29 δ) (hf : δ f = x)
    (hs : z221 B δ) (hb : 1 ≤ B) (hf' : f ∈ B) (hx : x ∈ B)
    {t : ℕ} (c : Fin t → E) (hc : ∀ i, z74 f (1 : Submodule K E) (c i))
    (hz : ∃ i, c i ≠ 0) (hr : ∑ i, c i*x^(i.val+1) = 0) :
    ∃ m : ℕ, x^(m+1) ∈ z106 B f m := by
  classical
  choose d a ha hl using fun i => mvLead hb hf' hx (hc i) i.val
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs' : s.Nonempty := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := mvPick s hs' d
  let T := B^(j.val+d j) ⊔ z17 (f^(d j+1)) (B^j.val)
  have hp : ∑ i ∈ s.erase j, c i*x^(i.val+1) ∈ T := by
    apply Submodule.sum_mem
    intro i hi
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
    exact z754 hb hf' hx _ _ _ _ _ _ (hl i) (hmax _ hi hn)
  have hsum : ∑ i ∈ s, c i*x^(i.val+1) = 0 := by
    apply Eq.trans _ hr
    apply Finset.sum_filter_of_ne (p := fun i => c i ≠ 0)
    intro i _ hi hi'
    exact hi (by rw [hi',zero_mul])
  rw [← Finset.add_sum_erase _ _ hj] at hsum
  have ht : c j*x^(j.val+1) ∈ T := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact T.neg_mem hp
  have hu : c j*x^(j.val+1) - a j • (f^(d j)*x^(j.val+1)) ∈ T :=
    (show B^(j.val+d j) ≤ T from le_sup_left) (hl j)
  have he := T.sub_mem ht hu
  rw [sub_sub_cancel] at he
  exact ⟨_,z593 h hf hs hf' hx j.val (d j) (ha j (Finset.mem_filter.mp hj).2) he⟩
theorem z669 {C : Submodule K E} (f : E) (s : Finset E)
    (h : ∀ a ∈ s, z125 f C a) :
    ∃ c : E, c ≠ 0 ∧ z74 f (1 : Submodule K E) c ∧ ∀ a ∈ s, z74 f C (c*a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,mtMem f (Submodule.one_le.mp le_rfl),by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x,hx,hp,hq⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨y,hy,hr,ht⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨x*y,mul_ne_zero hx hy,z208 hp hr,fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [mul_assoc]
      exact z208 hp ht
    rw [mul_comm x y,mul_assoc]
    exact z208 hr (hq _ hb)
theorem z466 [CharZero K] {δ : E →+ E} (h : z29 δ) (hf : δ f = x)
    (hs : z221 B δ) (hb : 1 ≤ B) (hf' : f ∈ B) (hx : x ∈ B)
    {F : Type} [Field F] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
    (hc : ∀ z : F, z125 f (1 : Submodule K E) (algebraMap F E z))
    {d : ℕ} (hd : ∀ j : ℕ, z3 (z62 F (B ^ j)) ≤ d) [Module.Finite K B] :
    ∃ m : ℕ, x^(m+1) ∈ z106 B f m := by
  classical
  let U := z62 F (B^(d+1))
  have := z65 B (d+1)
  have : Module.Finite F U := (z230 F (B^(d+1))).1
  let v : Fin (d+1) → E := fun i => x^(i.val+1)
  have hm (i : Fin (d+1)) : v i ∈ U :=
    z149 (z52 hb (show i.val+1 ≤ d+1 from i.isLt) (B.pow_mem_pow hx _))
  have hn : ¬ LinearIndependent F v := by
    intro hv
    have hl : LinearIndependent F (fun i => (⟨v i,hm i⟩ : U)) := by
      apply LinearIndependent.of_comp U.subtype
      exact hv
    have hu := hl.fintype_card_le_finrank.trans (hd _)
    simp at hu
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨a,ha,i,hi⟩ := hn
  let b := fun j => algebraMap F E (a j)
  obtain ⟨c,hc',_,hp⟩ := z669 f (Finset.univ.image b)
    (C := (1 : Submodule K E)) (by
      intro y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact hc _)
  refine z552 h hf hs hb hf' hx (fun j => c*b j)
    (fun j => hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    ⟨i,mul_ne_zero hc' ((map_ne_zero _).mpr hi)⟩ ?_
  have hh := congrArg (fun z => c*z) ha
  simpa only [v,b,Algebra.smul_def,Finset.mul_sum,mul_assoc,mul_zero] using hh
end
section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {B U V : Submodule K E} {f : E}
theorem z318 (B : Submodule K E) (f : E) (i j : ℕ) :
    z106 B f i * B^j ≤ z106 B f (i+j) := by
  rw [z106,z106,z100,pow_add]
  apply sup_le_sup le_rfl
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,hu,rfl⟩ v hv
  exact ⟨u*v,Submodule.mul_mem_mul hu hv,(mul_assoc _ _ _).symm⟩
set_option maxHeartbeats 750000 in
theorem mvBin (hu : U ≤ B) (hv : V ≤ B) (i j : ℕ) :
    (U ⊔ V)^(i+j+1) ≤ U^(i+1) * B^j ⊔ V^(j+1) * B^i := by
  have hw := sup_le hu hv
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Nat.zero_add,pow_zero,pow_one,mul_one] at ih ⊢
      rw [pow_succ' (U ⊔ V),z100]
      apply sup_le ((z27 le_rfl (z40 hw _)).trans le_sup_left)
      apply (z27 le_rfl ih).trans
      rw [z168,← mul_assoc, mul_comm V U, mul_assoc, ← pow_succ' V]
      exact sup_le_sup (z27 le_rfl ((z27 hv le_rfl).trans_eq (pow_succ' _ _).symm)) le_rfl
  | succ i ih =>
    induction j with
    | zero =>
      simp only [Nat.add_zero,Nat.zero_add,pow_zero,pow_one,mul_one]
      rw [pow_succ' (U ⊔ V),z100]
      refine sup_le ?_ ((z27 (le_refl V) (z40 hw (i+1))).trans le_sup_right)
      have hh := ih 0
      simp only [Nat.add_zero,Nat.zero_add,pow_zero,pow_one,mul_one] at hh
      apply (z27 le_rfl hh).trans
      rw [z168, ← mul_assoc, mul_comm U V, mul_assoc, ← pow_succ' U]
      exact sup_le_sup le_rfl (z27 le_rfl ((z27 hu le_rfl).trans_eq (pow_succ' _ _).symm))
    | succ j jh =>
      rw [pow_succ' (U ⊔ V),z100]
      apply sup_le
      · have hh := ih (j+1)
        rw [show i+1+(j+1) = i+(j+1)+1 by omega]
        apply (z27 le_rfl hh).trans
        rw [z168,← mul_assoc,← pow_succ' U, mul_left_comm U]
        exact sup_le_sup le_rfl (z27 le_rfl ((z27 hu le_rfl).trans_eq (pow_succ' _ _).symm))
      apply (z27 le_rfl jh).trans
      rw [z168, mul_left_comm V, ← mul_assoc V, ← pow_succ' V]
      exact sup_le_sup (z27 le_rfl ((z27 hv le_rfl).trans_eq (pow_succ' _ _).symm)) le_rfl
theorem z578 (x : E) (j : ℕ) :
    (Submodule.span K {x})^j ≤ Submodule.span K {x^j} := by
  induction j with
  | zero => simp [Submodule.one_eq_span]
  | succ j ih =>
    rw [pow_succ]
    apply (z27 ih le_rfl).trans
    apply Submodule.mul_le.mpr
    intro u hu v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [smul_mul_assoc,mul_smul_comm,← pow_succ]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
theorem z688 (B : Submodule K E) (f : E) (s : Finset E)
    (h : ∀ x ∈ s, x ∈ B ∧ ∃ m : ℕ, x^(m+1) ∈ z106 B f m) :
    ∃ m : ℕ, (Submodule.span K (s : Set E))^(m+1) ≤ z106 B f m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨hx,i,hi⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨j,hj⟩ := ih (fun y hy => h _ (Finset.mem_insert_of_mem hy))
    refine ⟨i+j,?_⟩
    rw [Finset.coe_insert,Submodule.span_insert]
    have hu : Submodule.span K {x} ≤ B :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hv : Submodule.span K (s : Set E) ≤ B :=
      Submodule.span_le.mpr (fun y hy => (h y (Finset.mem_insert_of_mem hy)).1)
    apply (mvBin hu hv i j).trans
    apply sup_le
    · have he : (Submodule.span K {x})^(i+1) ≤ z106 B f i :=
        (z578 x _).trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hi))
      exact (z27 he le_rfl).trans (z318 B f _ _)
    rw [add_comm i j]
    exact (z27 hj le_rfl).trans (z318 B f _ _)
theorem z484 {s : Finset E} (hs : Submodule.span K (s : Set E) = B)
    (h : ∀ x ∈ s, ∃ m : ℕ, x^(m+1) ∈ z106 B f m) : z308 B f := by
  obtain ⟨m,hm⟩ := z688 B f s (fun x hx =>
    ⟨hs ▸ (Submodule.subset_span (show x ∈ (s : Set E) from hx)),h x hx⟩)
  rw [hs] at hm
  refine ⟨m,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  change B^(m+k+1) ≤ z106 B f (m+k)
  rw [show m+k+1=m+1+k by omega,pow_add]
  exact (z27 hm le_rfl).trans (z318 B f _ _)
end
section
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
def z231 (K : Type) [Field K] [Algebra K F] (f : F) :=
  ∀ y : F, ∃ p q : Polynomial K, q ≠ 0 ∧ y * Polynomial.aeval f q = Polynomial.aeval f p
def z67 (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra F E]
    (f y d : F) :=
  ∀ δ : E →+ E, z29 δ → z126 K δ →
    ∃ a : F, δ (algebraMap F E f) * algebraMap F E d =
      δ (algebraMap F E y) + algebraMap F E a
variable {f y z d e : F}
theorem z262 (f : F) (a : K) :
    z67 K E f (algebraMap K F a) 0 := by
  intro δ _ hc
  obtain ⟨b,hb⟩ := hc a
  refine ⟨-algebraMap K F b,?_⟩
  rw [map_zero,mul_zero,map_neg,← IsScalarTower.algebraMap_apply K F E,
    ← IsScalarTower.algebraMap_apply K F E,hb,add_neg_cancel]
theorem mwVar (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra F E] (f : F) :
    z67 K E f f 1 := by
  intro δ _ _
  exact ⟨0,by rw [map_one,mul_one,map_zero,add_zero]⟩
omit [Algebra K F] [IsScalarTower K F E] in
theorem mwAdd (hy : z67 K E f y d) (hz : z67 K E f z e) :
    z67 K E f (y+z) (d+e) := by
  intro δ h hc
  obtain ⟨a,ha⟩ := hy δ h hc
  obtain ⟨b,hb⟩ := hz δ h hc
  refine ⟨a+b,?_⟩
  simp only [map_add,mul_add,ha,hb]
  ring
omit [Algebra K F] [IsScalarTower K F E] in
theorem mwMul (hy : z67 K E f y d) (hz : z67 K E f z e) :
    z67 K E f (y*z) (y*e+d*z) := by
  intro δ h hc
  obtain ⟨a,ha⟩ := hy δ h hc
  obtain ⟨b,hb⟩ := hz δ h hc
  refine ⟨y*b+a*z,?_⟩
  simp only [map_add,map_mul,h _ _]
  linear_combination (algebraMap F E z)*ha + (algebraMap F E y)*hb
omit [Algebra K F] [IsScalarTower K F E] in
theorem mwInv (hy : z67 K E f y d) (hn : y ≠ 0) :
    z67 K E f y⁻¹ (-d/y^2) := by
  intro δ h hc
  obtain ⟨a,ha⟩ := hy δ h hc
  have hn' : algebraMap F E y ≠ 0 := (map_ne_zero _).mpr hn
  have hh := h (algebraMap F E y) (algebraMap F E y)⁻¹
  rw [mul_inv_cancel₀ hn',z319 h] at hh
  refine ⟨-a/y^2,?_⟩
  rw [map_div₀,map_neg,map_pow,map_inv₀,map_div₀,map_neg,map_pow]
  field_simp
  field_simp at hh
  linear_combination -ha + hh
theorem z617 (f : F) (p : Polynomial K) :
    ∃ d, z67 K E f (Polynomial.aeval f p) d := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C]; exact ⟨_,z262 f a⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    rw [map_add]
    exact ⟨_,mwAdd hd he⟩
  | monomial n a ih =>
    obtain ⟨d,hd⟩ := ih
    rw [pow_succ,← mul_assoc,map_mul,Polynomial.aeval_X]
    exact ⟨_,mwMul hd (mwVar K E f)⟩
theorem z652 (ht : Transcendental K f) (hg : z231 K f) (y : F) :
    ∃ d, z67 K E f y d := by
  obtain ⟨p,q,hq,he⟩ := hg y
  obtain ⟨a,ha⟩ := z617 (E := E) f p
  obtain ⟨b,hb⟩ := z617 (E := E) f q
  have hn : Polynomial.aeval f q ≠ 0 := fun e =>
    hq ((transcendental_iff_injective.mp ht) (e.trans (map_zero _).symm))
  rw [show y = Polynomial.aeval f p * (Polynomial.aeval f q)⁻¹ from
    by rw [← he,mul_assoc,mul_inv_cancel₀ hn,mul_one]]
  exact ⟨_,mwMul ha (mwInv hb hn)⟩
def z283 (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra F E] (f : F) :=
  ∃ δ : E →+ E, z29 δ ∧ z126 K δ ∧ δ (algebraMap F E f) ∉ Set.range (algebraMap F E)
omit [Algebra K F] [IsScalarTower K F E] in
theorem z215 (hw : z283 K E f)
    (hd : z67 K E f y d) (he : z67 K E f y e) : d = e := by
  obtain ⟨δ,h,hc,hn⟩ := hw
  obtain ⟨a,ha⟩ := hd δ h hc
  obtain ⟨b,hb⟩ := he δ h hc
  by_contra hne
  apply hn
  refine ⟨(a-b)/(d-e),?_⟩
  rw [map_div₀,div_eq_iff ((map_ne_zero _).mpr (sub_ne_zero.mpr hne)),
    map_sub,map_sub,mul_sub,ha,hb]
  abel
theorem mwD (hw : z283 K E f) (ht : Transcendental K f) (hg : z231 K f) :
    ∃ D : F →+ F, z29 D ∧ D f = 1 ∧ (∀ a : K, D (algebraMap K F a) = 0) ∧
      ∀ y, z67 K E f y (D y) := by
  choose g hg' using z652 (E := E) ht hg
  let D : F →+ F := {
    toFun := g
    map_zero' := z215 hw (hg' 0) (by simpa using z262 (E := E) f (0 : K))
    map_add' := fun y z => z215 hw (hg' _) (mwAdd (hg' _) (hg' _)) }
  exact ⟨D,fun y z => z215 hw (hg' _) (mwMul (hg' _) (hg' _)),
    z215 hw (hg' _) (mwVar K E _),
    fun a => z215 hw (hg' _) (z262 _ _),hg'⟩
theorem mwExt {D : F →+ F} (h : z29 D) (ht : Transcendental K f)
    (hg : z231 K f) (hf : D f = 0) (hc : ∀ a : K, D (algebraMap K F a) = 0)
    (y : F) : D y = 0 := by
  have hp (p : Polynomial K) : D (Polynomial.aeval f p) = 0 := by
    induction p using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C,hc]
    | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,h,ih,Polynomial.aeval_X,hf,mul_zero,zero_mul,add_zero]
  obtain ⟨p,q,hq,he⟩ := hg y
  have hn : Polynomial.aeval f q ≠ 0 := fun e =>
    hq ((transcendental_iff_injective.mp ht) (e.trans (map_zero _).symm))
  have hd := congrArg D he
  rw [h,hp,hp,mul_zero,zero_add] at hd
  exact (mul_eq_zero.mp hd).resolve_right hn
theorem mwComm {D S : F →+ F} (hd : z29 D) (hs : z29 S)
    (ht : Transcendental K f) (hg : z231 K f) (hf : D f = 1) (hsf : S f = 0)
    (hc : ∀ a : K, D (algebraMap K F a) = 0) (hsc : z126 K S)
    (y : F) : S (D y) = D (S y) := by
  let T := S.comp D - D.comp S
  have hl : z29 T := by
    intro a b
    simp only [T,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,hs _ _,hd _ _,map_add]
    ring
  have h1 : T f = 0 := by
    change S (D f) - D (S f) = 0
    rw [hf,z319 hs,hsf,map_zero,sub_zero]
  have h2 (a : K) : T (algebraMap K F a) = 0 := by
    obtain ⟨b,hb⟩ := hsc a
    change S (D _) - D (S _) = 0
    rw [hc,hb,hc,map_zero,sub_zero]
  exact sub_eq_zero.mp (mwExt hl ht hg h1 h2 y)
set_option maxHeartbeats 600000 in
theorem mwLift {D : F →+ F} (hd : z29 D) (ht : Transcendental K f)
    (hg : z231 K f) (hf : D f = 1) (hc : ∀ a : K, D (algebraMap K F a) = 0)
    (hw : ∀ y, z67 K E f y (D y)) {δ : E →+ E} (h : z29 δ) (hδ : z126 K δ) :
    z449 D δ (δ (algebraMap F E f)) := by
  let x := δ (algebraMap F E f)
  choose g hg' using fun y => hw y δ h hδ
  have he (a : F) : algebraMap F E (g a) = x * algebraMap F E (D a) - δ (algebraMap F E a) :=
    eq_sub_of_add_eq' (hg' a).symm
  have hi := (algebraMap F E).injective
  let S : F →+ F := {
    toFun := g
    map_zero' := hi (by simp only [he,map_zero,mul_zero,sub_zero])
    map_add' := fun a b => hi (by simp only [he,map_add]; ring) }
  have hs (a : F) : algebraMap F E (S a) = x * algebraMap F E (D a) - δ (algebraMap F E a) := he _
  have hl : z29 S := by
    intro a b
    apply hi
    simp only [hs,hd _ _,map_add,map_mul,h _ _]
    ring
  have h1 : S f = 0 := by
    apply hi
    rw [hs,hf,map_one,mul_one,map_zero]
    exact sub_self _
  have h2 : z126 K S := by
    intro a
    obtain ⟨b,hb⟩ := hδ a
    refine ⟨-b,hi ?_⟩
    rw [hs,hc,map_zero,mul_zero,zero_sub,← IsScalarTower.algebraMap_apply K F E,hb,
      ← IsScalarTower.algebraMap_apply K F E,map_neg]
  exact ⟨S,mwComm hd hl ht hg hf h1 hc h2,fun a =>
    by rw [hs,sub_sub_cancel]⟩
end
section
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
theorem z623 (f : F) (p : Polynomial K) :
    z74 (algebraMap F E f) (1 : Submodule K E) (algebraMap F E (Polynomial.aeval f p)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C,← IsScalarTower.algebraMap_apply K F E]
    exact mtMem _ (Submodule.mem_one.mpr ⟨_,rfl⟩)
  | add p q hp hq => rw [map_add,map_add]; exact mtAdd hp hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,Polynomial.aeval_X,mul_comm]
    exact z628 ih
theorem mxFrac {f : F} (ht : Transcendental K f) (hg : z231 K f) (z : F) :
    z125 (algebraMap F E f) (1 : Submodule K E) (algebraMap F E z) := by
  obtain ⟨p,q,hq,he⟩ := hg z
  have hn : Polynomial.aeval f q ≠ 0 := fun e =>
    hq ((transcendental_iff_injective.mp ht) (e.trans (map_zero _).symm))
  refine ⟨_,(map_ne_zero (algebraMap F E)).mpr hn,z623 f q,?_⟩
  rw [mul_comm,← map_mul,he]
  exact z623 f p
theorem z655 {δ : E →+ E} {s : Set E} {B : Submodule K E} (hl : z29 δ)
    (hc : z126 K δ) (hs : Submodule.span K s = B) (hz : ∀ x ∈ s, δ x = 0) :
    z221 B δ := by
  have hb (y : E) (hy : y ∈ B) : δ y ∈ B := by
    rw [← hs] at hy ⊢
    induction hy using Submodule.span_induction with
    | mem x hx => rw [hz x hx]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a y hy ih =>
      obtain ⟨b,hb⟩ := hc a
      rw [Algebra.smul_def,hl,hb,← Algebra.smul_def,← Algebra.smul_def]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a ih) (Submodule.smul_mem _ b hy)
  intro j
  induction j with
  | zero =>
    rw [pow_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    obtain ⟨b,hb⟩ := hc a
    exact Submodule.mem_one.mpr ⟨b,hb.symm⟩
  | succ j ih =>
    rw [pow_succ]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      rw [hl]
      exact Submodule.add_mem _ (Submodule.mul_mem_mul hu (hb _ hv))
        (Submodule.mul_mem_mul (ih _ hu) hv)
    · intro x y hx hy
      rw [map_add]; exact Submodule.add_mem _ hx hy
theorem z511 (s : Set E) {A : Submodule K E} (hs : Submodule.span K s = A)
    [Module.Finite K A] :
    ∃ u : Fin (z3 A) → E, LinearIndependent K u ∧ ∀ i, u i ∈ s := by
  classical
  obtain ⟨b,hb,hspan,hli⟩ := exists_linearIndependent K s
  have he := hspan.trans hs
  have hm : ∀ x : b, x.val ∈ A :=
    fun x => hs ▸ (Submodule.subset_span (hb x.property))
  have hi : LinearIndependent K (fun x : b => (⟨x.val,hm x⟩ : A)) :=
    LinearIndependent.of_comp A.subtype hli
  have := hi.finite
  let := Fintype.ofFinite b
  have hc : z3 A = Fintype.card b := by
    have hf := Module.finrank_eq_card_basis (Module.Basis.span hli)
    rw [Subtype.range_coe,he] at hf
    exact hf
  let e := (Fintype.equivFinOfCardEq hc.symm).symm
  exact ⟨_,hli.comp e e.injective,fun i => hb (e i).property⟩
end
section
variable {n : ℕ} {X : H → z4 n} {R S : z4 n → ℕ} {B : z4 n}
    {K F E : Type} [Field K] [Field F] [Field E] [CharZero K]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    {U : z4 n → Submodule K E} {P : z4 n → Submodule F E} {f : F}
def z570 (X : H → z4 n) (U : z4 n → Submodule K E)
    (s : Finset E) (g : E) :=
  ∃ Z : z4 n → Set E, (∀ A, z5 X A → Submodule.span K (Z A) = U A) ∧
    ∀ x ∈ s, ∃ δ : E →+ E, z29 δ ∧ z126 K δ ∧ δ g = x ∧
      ∀ A, z5 X A → ∀ u ∈ Z A, δ u = 0
set_option maxHeartbeats 600000 in
theorem mxStep (p : z22 X) (hb : z44 X B)
    (q : z76 X R K E U) (q' : z76 X S F E P)
    (he : ∀ A, z5 X A → P A = z62 F (U A))
    (hf : algebraMap F E f ∈ U B) (ht : Transcendental K f) (hg : z231 K f)
    (s : Finset E) (hs : Submodule.span K (s : Set E) = U B)
    (hd : z570 X U s (algebraMap F E f)) :
    z344 X R S B := by
  have hn : f ≠ 0 := by
    intro hh
    rw [hh] at ht
    exact ht isAlgebraic_zero
  obtain ⟨Z,hz,hdir⟩ := hd
  have hspan : P B = Submodule.span F (s : Set E) := by
    rw [he B hb.1, z62,← hs,Submodule.span_span_of_tower]
  have hrank (j : ℕ) : z3 (z62 F (U B ^ j)) = S (B ^ j) := by
    rw [← z329 q hb.1,← he _ (z12 hb.1 _),q'.rank _ (z12 hb.1 _)]
  have hxi (x : E) (h : x ∈ s) : x ∈ U B := by
    rw [← hs]
    exact Submodule.subset_span h
  have := z117 p q hb.1
  refine ⟨K,F,E,‹Field K›,‹Field F›,‹Field E›,‹Algebra K F›,‹Algebra F E›,‹Algebra K E›,
    ‹IsScalarTower K F E›,U,P,f,q,q',he,hf,hn,z639 ht,?_,?_⟩
  · intro hbig A ha
    have hw : z283 K E f := by
      by_contra hno
      have hle : P B ≤ 1 := by
        rw [hspan]
        apply Submodule.span_le.mpr
        intro x hx
        obtain ⟨δ,hδ,hc,hd',_⟩ := hdir x hx
        apply Submodule.mem_one.mpr
        by_contra hh
        exact hno ⟨δ,hδ,hc,hd' ▸ hh⟩
      have h1 := le_antisymm hle (z89 p q' hb.1)
      apply hbig
      intro j
      rw [← z152 q' hb.1,h1,one_pow,Submodule.one_eq_span]
      exact (finrank_span_le_card (R := F) ({1} : Set E)).trans (by simp)
    obtain ⟨D,hD,hfD,hcD,hwD⟩ := mwD hw ht hg
    have := z117 p q ha
    obtain ⟨u,hu,hu'⟩ := z511 (Z A) (hz A ha)
    rw [← q.rank A ha]
    refine z360 u hu ?_ hD (z762 hD hfD ht hcD hg) ?_
    · intro i
      rw [he A ha]
      apply z149
      rw [← hz _ ha]
      exact Submodule.subset_span (hu' i)
    rw [hspan]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨δ,hδ,hc,hx',hz'⟩ := hdir x hx
    refine ⟨δ,hδ,?_,fun i => hz' A ha _ (hu' i)⟩
    rw [← hx']
    exact mwLift hD ht hg hfD hcD hwD hδ hc
  intro d hd'
  have hr (j : ℕ) := (hrank j).le.trans (hd' j)
  have hfrac := mxFrac (E := E) ht hg
  refine ⟨z484 hs ?_,z742 _ hfrac hr⟩
  intro x hx
  obtain ⟨δ,hδ,hc,hx',hz'⟩ := hdir x hx
  exact z466 hδ hx' (z655 hδ hc (hz _ hb.1) (hz' _ hb.1))
    (z89 p q hb.1) hf (hxi _ hx) hfrac hr
end
section
variable {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
theorem myPoly (f : F) (p : Polynomial K) :
    z67 K E f (Polynomial.aeval f p) (Polynomial.aeval f (Polynomial.derivative p)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C,Polynomial.derivative_C,map_zero]
    exact z262 f a
  | add p q hp hq => rw [map_add,map_add,map_add]; exact mwAdd hp hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,
      mul_one,map_add,map_mul,map_mul,Polynomial.aeval_X,add_comm]
    simpa only [map_mul,Polynomial.aeval_X,mul_one] using mwMul ih (mwVar K E f)
theorem z757 [CharZero K] {f : F} (hi : IsIntegral K f)
    {δ : E →+ E} (h : z29 δ) (hc : z126 K δ) :
    δ (algebraMap F E f) ∈ Set.range (algebraMap F E) := by
  let p := minpoly K f
  have hn : Polynomial.aeval f (Polynomial.derivative p) ≠ 0 := by
    intro hz
    have h0 : p.natDegree ≠ 0 := (minpoly.natDegree_pos hi).ne'
    have hp : Polynomial.derivative p ≠ 0 := mt Polynomial.derivative_eq_zero.mp h0
    have hh := Polynomial.degree_le_of_dvd (minpoly.dvd K f hz) hp
    exact (not_lt_of_ge hh) (Polynomial.degree_derivative_lt (minpoly.ne_zero hi))
  obtain ⟨a,ha⟩ := myPoly f p δ h hc
  rw [show Polynomial.aeval f p = 0 from minpoly.aeval _ _,map_zero,map_zero,zero_add] at ha
  exact ⟨a / Polynomial.aeval f (Polynomial.derivative p),
    by rw [map_div₀,div_eq_iff ((map_ne_zero _).mpr hn)]; exact ha.symm⟩
theorem z735 {B : Submodule K E} [Module.Finite K F]
    (hl : z62 F B ≤ 1) (j : ℕ) : z3 (B ^ j) ≤ Module.finrank K F := by
  let v := (Algebra.linearMap F E).restrictScalars K
  have he : B^j ≤ LinearMap.range v := by
    induction j with
    | zero =>
      rw [pow_zero]
      intro x hx
      obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
      exact ⟨algebraMap K F a,(IsScalarTower.algebraMap_apply K F E a).symm⟩
    | succ j ih =>
      rw [pow_succ]
      apply Submodule.mul_le.mpr
      intro x hx y hy
      obtain ⟨a,ha⟩ := ih hx
      obtain ⟨b,hb⟩ := Submodule.mem_one.mp (hl (z149 hy))
      exact ⟨a*b,by
        change algebraMap F E (a*b) = _
        rw [map_mul,hb]
        exact congrArg (fun t => t*y) ha⟩
  exact (Submodule.finrank_mono he).trans (LinearMap.finrank_range_le v)
end
section
variable {n : ℕ} {X : H → z4 n} {E K : Type} [Field E] [Field K]
    [Algebra ℚ E] [Algebra ℚ K] [Algebra K E] [IsScalarTower ℚ K E]
def myP (K : Type) [Field K] [Algebra K E] (ι : z6 n →ₐ[ℚ] E) (A : z4 n) :
    Submodule K E := Submodule.span K (ι '' (A : Set (z6 n)))
omit [Algebra ℚ K] [IsScalarTower ℚ K E] in
theorem z322 (ι : z6 n →ₐ[ℚ] E) {A B : z4 n} (h : A ≤ B) :
    myP K ι A ≤ myP K ι B :=
  Submodule.span_mono (Set.image_mono h)
theorem myOne (ι : z6 n →ₐ[ℚ] E) : myP K ι 1 = 1 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp ha
    exact Submodule.mem_one.mpr ⟨algebraMap ℚ K c,by
      rw [ι.commutes, IsScalarTower.algebraMap_apply ℚ K E]⟩
  exact Submodule.one_le.mpr (Submodule.subset_span
    ⟨1,Submodule.one_le.mp (le_refl (1 : z4 n)),map_one ι⟩)
omit [Algebra ℚ K] [IsScalarTower ℚ K E] in
theorem myMul (ι : z6 n →ₐ[ℚ] E) (A B : z4 n) :
    myP K ι (A*B) = myP K ι A * myP K ι B := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro x hx y hy
      rw [map_mul]
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨x,hx,rfl⟩)
        (Submodule.subset_span ⟨y,hy,rfl⟩)
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  rw [myP,myP,myP,Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨_,Submodule.mul_mem_mul hx hy,map_mul _ _ _⟩
omit [Algebra ℚ K] [IsScalarTower ℚ K E] in
theorem mySup (ι : z6 n →ₐ[ℚ] E) (A B : z4 n) :
    myP K ι (A⊔B) = myP K ι A ⊔ myP K ι B := by
  apply le_antisymm _ (sup_le (z322 ι le_sup_left) (z322 ι le_sup_right))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨y,hy,rfl⟩,
    _,Submodule.subset_span ⟨z,hz,rfl⟩,(map_add ι _ _).symm⟩
end
section
variable {K E : Type} [Field K] [Field E] [Algebra K E]
theorem z541 (g : E) (f : IntermediateField.adjoin K ({g} : Set E))
    (he : (f : E) = g) : z231 K f := by
  let F := IntermediateField.adjoin K ({g} : Set E)
  intro y
  by_cases h0 : y = 0
  · exact ⟨0,1,one_ne_zero,by rw [h0,zero_mul,map_zero]⟩
  obtain ⟨p,q,hq⟩ := (IntermediateField.mem_adjoin_simple_iff K (α := g) (y : E)).mp y.property
  have hn : Polynomial.aeval g q ≠ 0 := by
    intro hh
    rw [hh,div_zero] at hq
    exact h0 (Subtype.ext hq)
  refine ⟨p,q,fun hz => hn (by rw [hz,map_zero]),?_⟩
  have hx : algebraMap F E f = g := he
  apply (algebraMap F E).injective
  rw [map_mul,← Polynomial.aeval_algebraMap_apply,← Polynomial.aeval_algebraMap_apply,hx]
  exact (eq_div_iff hn).mp hq
theorem z733 {B : Submodule K E} {s : Finset E} (hs : Submodule.span K (s : Set E) = B)
    (g : E) (f : IntermediateField.adjoin K ({g} : Set E)) (he : (f : E) = g)
    (hd : ∀ x ∈ s, ∃ δ : E →+ E, z29 δ ∧ z126 K δ ∧ δ g = x)
    [CharZero K] (hu : ¬ ∃ a : ℕ, ∀ j : ℕ, z3 (B ^ j) ≤ a) :
    Transcendental K f := by
  intro h
  let F := IntermediateField.adjoin K ({g} : Set E)
  have hi : IsIntegral K f := h.isIntegral
  have hx : algebraMap F E f = g := he
  have hg : IsIntegral K g := by rw [← hx]; exact hi.map (IsScalarTower.toAlgHom K F E)
  have hf : Module.Finite K F := IntermediateField.adjoin.finiteDimensional hg
  apply hu
  have hl : z62 F B ≤ 1 := by
    rw [z62,← hs,Submodule.span_span_of_tower]
    apply Submodule.span_le.mpr
    intro x hx'
    obtain ⟨δ,hδ,hc,hd'⟩ := hd x hx'
    rw [← hd',← hx]
    exact Submodule.mem_one.mpr (z757 hi hδ hc)
  exact ⟨_,z735 hl⟩
end
section
variable {n : ℕ} {X : H → z4 n} {E : Type} [Field E] [CharZero E]
theorem z457 (p : z22 X) (ι : z6 n →ₐ[ℚ] E)
    (K : IntermediateField ℚ E) {A : z4 n} (ha : z5 X A) :
    Module.Finite K ↥(myP K ι A) := by
  have := p.fin
  have := z75 (z140 (p.one 1) (p.cmp 1) ha)
  exact (z230 K (A.map ι.toLinearMap)).1
def z135 (ι : z6 n →ₐ[ℚ] E) (Y : z14 n → IntermediateField ℚ E)
    (L : z14 n) (A : z4 n) : ℕ := by
  classical
  exact if 1 ∈ L then 0 else z3 (myP (Y L) ι A)
theorem z250 (p : z22 X) (ι : z6 n →ₐ[ℚ] E)
    (Y : z14 n → IntermediateField ℚ E) {L : z14 n} (hl : z10 X L)
    (A : z4 n) : z135 ι Y L A = z3 (myP (Y L) ι A) := by
  classical
  exact if_neg (fun h => mpNone p (hl _ h))
theorem z516 (p : z22 X) (ι : z6 n →ₐ[ℚ] E)
    (Y : z14 n → IntermediateField ℚ E) {L : z14 n} (hl : z10 X L) :
    z76 X (z135 ι Y L) (Y L) E (myP (Y L) ι) :=
  ⟨myOne ι,fun _ _ _ _ h => z322 ι h,fun A B _ _ => myMul ι A B,
    fun A B _ _ => mySup ι A B,z457 p ι _ (.atom _),fun A _ => (z250 p ι Y hl A).symm⟩
def z404 (X : H → z4 n) (ι : z6 n →ₐ[ℚ] E)
    (K M : IntermediateField ℚ E) (B : z4 n) :=
  ∃ (g : E) (s : Finset E),
    M = (IntermediateField.adjoin K ({g} : Set E)).restrictScalars ℚ ∧
    g ∈ myP K ι B ∧ Submodule.span K (s : Set E) = myP K ι B ∧
    z570 X (myP K ι) s g
set_option maxHeartbeats 700000 in
theorem myStep (p : z22 X) (ι : z6 n →ₐ[ℚ] E)
    (Y : z14 n → IntermediateField ℚ E) {L : z14 n} (hl : z10 X L)
    (hu : ¬ z24 X (z135 ι Y) L) {B : z4 n} (hb : z44 X B)
    (h : z404 X ι (Y L) (Y (B ::ₘ L)) B) :
    z344 X (z135 ι Y L) (z135 ι Y (B ::ₘ L)) B := by
  obtain ⟨g,s,he,hg,hs,hd⟩ := h
  let K := Y L
  let F := IntermediateField.adjoin K ({g} : Set E)
  let f : F := ⟨g,IntermediateField.mem_adjoin_simple_self K g⟩
  have q := z516 p ι Y hl
  have hU : ¬ ∃ a : ℕ, ∀ j : ℕ, z3 (myP K ι B ^ j) ≤ a := by
    rintro ⟨a,ha⟩
    apply hu
    obtain ⟨k,hk⟩ := z172 q hb.1 (.atom 1) hb.2
    have := z117 p q hb.1
    refine ⟨a,?_⟩
    rintro _ ⟨j,rfl⟩
    change z135 ι Y L (X 1 ^ j) ≤ _
    rw [← z152 q (.atom 1)]
    have := z65 (myP K ι B) k
    have := z65 (myP K ι B ^ k) j
    have hu' := ha (k*j)
    rw [pow_mul] at hu'
    exact (Submodule.finrank_mono (z40 hk j)).trans hu'
  have ht : Transcendental K f := by
    apply z733 hs g _ rfl _ hU
    obtain ⟨Z,hz,hδ⟩ := hd
    intro x hx
    obtain ⟨δ,h,hc,hd',_⟩ := hδ x hx
    exact ⟨δ,h,hc,hd'⟩
  have q' : z76 X (z135 ι Y (B ::ₘ L)) F E (myP F ι) := by
    have qi := z516 p ι Y (z104 hb hl)
    rw [he] at qi
    exact qi
  refine mxStep p hb q q' ?_ hg ht (z541 g f rfl) s hs hd
  intro A _
  rw [myP,z62,myP,Submodule.span_span_of_tower]
theorem z661 (p : z22 X) (ι : z6 n →ₐ[ℚ] E)
    (Y : z14 n → IntermediateField ℚ E)
    (init : ∀ A, z5 X A → z3 (myP (Y 0) ι A) = z3 A)
    (inv : ∀ {b : ℕ} (x : Fin b → H) (g : H) (j : ℕ),
      z3 (myP (Y (z25 fun i => X (g*x i))) ι (X g ^ j)) =
      z3 (myP (Y (z25 (X ∘ x))) ι (X 1 ^ j)))
    (cuts : ∀ {L B}, z10 X L → z44 X B → z404 X ι (Y L) (Y (B ::ₘ L)) B) :
    z252 X (z135 ι Y) := by
  refine ⟨fun A ha => (z250 p ι Y z167 _).trans (init A ha),?_,?_,?_,
    fun hl hu hb => myStep p ι Y hl hu hb (cuts hl hb)⟩
  · intro L hl A B ha hb h
    rw [z250 p ι Y hl,z250 p ι Y hl]
    have := z457 p ι (Y L) hb
    exact Submodule.finrank_mono (z322 ι h)
  · intro L j
    simp [z135]
  intro b x g j
  rw [z250 p ι Y (z144 _ (fun i => z158 p (g*x i))),
    z250 p ι Y (z144 (X ∘ x) (fun i => z158 p (x i)))]
  exact inv x g j
end
section
variable {n : ℕ} {E : Type} [Field E] [CharZero E]
def z410 (G : z4 n → ℕ → E) (L : z14 n) : Set E := by
  classical
  exact {x | ∃ A i, i < L.count A ∧ G A i = x}
def z497 (C : Set E) (G : z4 n → ℕ → E) (L : z14 n) :=
  IntermediateField.adjoin ℚ (C ∪ z410 G L)
open scoped Classical in
omit [Field E] [CharZero E] in
theorem z643 (G : z4 n → ℕ → E) (L : z14 n) (B : z4 n)
    :
    z410 G (B ::ₘ L) = insert (G B (L.count B)) (z410 G L) := by
  classical
  ext x
  constructor
  · rintro ⟨A,i,hi,rfl⟩
    by_cases h : A = B
    · subst A
      rw [Multiset.count_cons_self] at hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact Or.inr ⟨_,_,h,rfl⟩
      exact Or.inl (congrArg _ h)
    rw [Multiset.count_cons_of_ne h] at hi
    exact Or.inr ⟨_,_,hi,rfl⟩
  rintro (rfl|⟨A,i,hi,rfl⟩)
  · exact ⟨B,_,by rw [Multiset.count_cons_self]; exact Nat.lt_succ_self _,rfl⟩
  refine ⟨A,i,?_,rfl⟩
  by_cases h : A = B
  · subst A; rw [Multiset.count_cons_self]; omega
  rwa [Multiset.count_cons_of_ne h]
end
section
variable {R E : Type} [CommRing R] [IsDomain R] [Field E] [Algebra R E]
    [IsFractionRing R E]
theorem z337 (R : Type) [CommRing R] [IsDomain R] [Algebra R E] [IsFractionRing R E]
    (x : E) :
    ∃ a b : R, algebraMap R E b ≠ 0 ∧ x * algebraMap R E b = algebraMap R E a := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R x
  have hn : algebraMap R E b ≠ 0 := fun h =>
    (nonZeroDivisors.ne_zero hb) (IsFractionRing.to_map_eq_zero_iff.mp h)
  exact ⟨a,b,hn,(eq_div_iff hn).mp he.symm⟩
def NaLaw (D : R →+ R) := ∀ u v, D (u*v) = u*D v + D u*v
set_option maxHeartbeats 600000 in
theorem naDer (D : R →+ R) (h : NaLaw D) :
    ∃ δ : E →+ E, z29 δ ∧ ∀ a : R, δ (algebraMap R E a) = algebraMap R E (D a) := by
  let φ := algebraMap R E
  let d := fun a => φ (D a)
  have dm (a b : R) : d (a*b) = φ a*d b + d a*φ b := by
    simp only [d,h _ _,map_add,map_mul]
  have da (a b : R) : d (a+b) = d a + d b := by simp [d]
  have d1 : d 1 = 0 := by
    have ht := dm 1 1
    simp only [one_mul,map_one,mul_one] at ht
    exact add_left_cancel (show d 1 + d 1 = d 1 + 0 by rw [← ht,add_zero])
  have ex (x : E) : ∃ y : E, ∀ a b : R, x*φ b = φ a → y*φ b = d a - x*d b := by
    obtain ⟨p,q,hq,hp⟩ := z337 R x
    change x * φ q = φ p at hp
    refine ⟨(d p - x*d q)/φ q,fun a b he => ?_⟩
    have heq : p*b = a*q := by
      apply IsFractionRing.injective R E
      change φ _ = φ _
      rw [map_mul,map_mul,← hp,← he]
      ring
    have hz := congrArg d heq
    rw [dm,dm,← hp,← he] at hz
    rw [div_mul_eq_mul_div,div_eq_iff hq]
    linear_combination hz
  choose g hg using ex
  have hφ (a : R) : g (φ a) = d a := by
    have hh := hg (φ a) a 1 (by rw [map_one,mul_one])
    rwa [map_one,mul_one,d1,mul_zero,sub_zero] at hh
  have add (x y : E) : g (x+y) = g x + g y := by
    obtain ⟨a,b,hb,ha⟩ := z337 R x
    obtain ⟨c,t,ht,hc⟩ := z337 R y
    change x * φ b = φ a at ha
    change y * φ t = φ c at hc
    have he : (x+y)*φ (b*t) = φ (a*t+c*b) := by
      rw [map_mul,map_add,map_mul,map_mul,← ha,← hc]
      ring
    have hh := hg _ _ _ he
    rw [map_mul,da,dm,dm,dm,← ha,← hc] at hh
    apply mul_right_cancel₀ (show φ b * φ t ≠ 0 from mul_ne_zero hb ht)
    linear_combination hh - φ t * hg x a b ha - φ b * hg y c t hc
  let δ : E →+ E := {
    toFun := g
    map_zero' := by simpa [d] using hφ 0
    map_add' := add }
  refine ⟨δ,?_,hφ⟩
  intro x y
  change g (x*y) = x*g y + g x*y
  obtain ⟨a,b,hb,ha⟩ := z337 R x
  obtain ⟨c,t,ht,hc⟩ := z337 R y
  change x * φ b = φ a at ha
  change y * φ t = φ c at hc
  have he : (x*y)*φ (b*t) = φ (a*c) := by
    rw [map_mul,map_mul,← ha,← hc]
    ring
  have hh := hg _ _ _ he
  rw [map_mul,dm,dm,← ha,← hc] at hh
  apply mul_right_cancel₀ (show φ b * φ t ≠ 0 from mul_ne_zero hb ht)
  linear_combination hh - (y * φ t) * hg x a b ha - (x * φ b) * hg y c t hc
end
section
variable {n : ℕ} {E : Type} [Field E] [CharZero E]
theorem z646 {δ : E →+ E} (h : z29 δ)
    (hQ : ∀ a : ℚ, δ (algebraMap ℚ E a) = 0)
    {s : Set E} (hs : ∀ x ∈ s, δ x ∈ IntermediateField.adjoin ℚ s) :
    z126 (IntermediateField.adjoin ℚ s) δ := by
  let K := IntermediateField.adjoin ℚ s
  have step (y : E) (hy : y ∈ K) : δ y ∈ K := by
    refine IntermediateField.adjoin_induction ℚ (p := fun x _ => δ x ∈ K)
      hs (fun a => by rw [hQ]; exact K.zero_mem) ?_ ?_ ?_ hy
    · intro x y _ _ hx hy
      rw [map_add]
      exact K.add_mem hx hy
    · intro x hx hd
      by_cases hn : x = 0
      · rw [hn,inv_zero,map_zero]; exact K.zero_mem
      have he := h x x⁻¹
      rw [mul_inv_cancel₀ hn,z319 h] at he
      have he' : δ x⁻¹ = -(δ x*x⁻¹)/x := by
        rw [eq_div_iff hn,mul_comm]
        exact eq_neg_of_add_eq_zero_left he.symm
      rw [he']
      exact K.div_mem (K.neg_mem (K.mul_mem hd (K.inv_mem hx))) hx
    intro x y hx hy hx' hy'
    rw [h]
    exact K.add_mem (K.mul_mem hx hy') (K.mul_mem hx' hy)
  intro a
  exact ⟨⟨δ a.val,step _ a.property⟩,rfl⟩
theorem nbAdj (s t : Set E) :
    IntermediateField.adjoin ℚ (s ∪ t) =
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ s) t).restrictScalars ℚ := by
  erw [IntermediateField.restrictScalars_adjoin ℚ (IntermediateField.adjoin ℚ s) t]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    apply IntermediateField.subset_adjoin
    exact hx.imp (fun h => IntermediateField.subset_adjoin ℚ s h) id
  apply IntermediateField.adjoin_le_iff.mpr
  apply Set.union_subset
  · exact IntermediateField.adjoin_le_iff.mpr
      (Set.Subset.trans Set.subset_union_left (IntermediateField.subset_adjoin _ _))
  exact Set.Subset.trans Set.subset_union_right (IntermediateField.subset_adjoin _ _)
end
section
variable {n : ℕ}
abbrev NcI (n : ℕ) := Σ A : z4 n, ℕ × Fin (z3 A)
abbrev NcR (n : ℕ) := MvPolynomial (NcI n) (z6 n)
abbrev NcE (n : ℕ) := FractionRing (NcR n)
def z95 (A : z4 n) (i : Fin (z3 A)) : z6 n := by
  classical
  exact if h : Module.Finite ℚ A then (Module.finBasis ℚ A i).val else 0
theorem z251 (A : z4 n) [h : Module.Finite ℚ A] (i : Fin (z3 A)) :
    z95 A i = (Module.finBasis ℚ A i).val := by
  simp [z95,h]
theorem ncMem (A : z4 n) (i : Fin (z3 A)) : z95 A i ∈ A := by
  classical
  by_cases h : Module.Finite ℚ A
  · rw [z251]; exact (Module.finBasis ℚ A i).property
  simp [z95,h]
def z68 (A : z4 n) (j : ℕ) (i : Fin (z3 A)) : NcI n := ⟨A,j,i⟩
def z26 (n : ℕ) : z6 n →ₐ[ℚ] NcE n :=
  ((algebraMap (NcR n) (NcE n)).comp MvPolynomial.C).toRatAlgHom
def ncX (i : NcI n) : NcE n := algebraMap (NcR n) (NcE n) (MvPolynomial.X i)
def ncG (A : z4 n) (j : ℕ) : NcE n :=
  ∑ i, ncX (z68 A j i) * z26 n (z95 A i)
def ncY (L : z14 n) :=
  z497 (Set.range (ncX (n := n))) ncG L
def ncS (A : z4 n) : Finset (NcE n) := by
  classical
  exact Finset.univ.image (fun i => z26 n (z95 A i))
theorem ncC (x : z6 n) :
    z26 n x = algebraMap (NcR n) (NcE n) (MvPolynomial.C x) := rfl
theorem z419 (K : IntermediateField ℚ (NcE n)) (A : z4 n)
    [Module.Finite ℚ A] :
    Submodule.span K (ncS A : Set (NcE n)) = myP K (z26 n) A := by
  classical
  apply le_antisymm
  · apply Submodule.span_mono
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x ∈ ncS A from hx)
    exact ⟨_,ncMem _ _,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  let b := Module.finBasis ℚ A
  have he : ∑ i, b.repr ⟨x,hx⟩ i • z95 A i = x := by
    simp only [z251]
    exact (map_sum A.subtype _ _).symm.trans (congrArg A.subtype (b.sum_repr ⟨x,hx⟩))
  rw [← he,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_rat_smul]
  apply Submodule.smul_of_tower_mem
  exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))
theorem z572 (L : z14 n) (i : NcI n) : ncX i ∈ ncY L :=
  IntermediateField.subset_adjoin ℚ _ (Or.inl (Set.mem_range_self _))
theorem ncGMem (L : z14 n) (A : z4 n) (j : ℕ) :
    ncG A j ∈ myP (ncY L) (z26 n) A := by
  unfold ncG
  apply Submodule.sum_mem
  intro i _
  let c : ncY L := ⟨_,z572 L (z68 A j i)⟩
  change c • z26 n (z95 A i) ∈ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,ncMem _ _,rfl⟩)
end
section
variable {n : ℕ}
theorem ndRat {E : Type} [Field E] [CharZero E] {δ : E →+ E}
    (h : z29 δ) (a : ℚ) : δ (algebraMap ℚ E a) = 0 := by
  have hh := map_rat_smul δ a (1 : E)
  simpa only [Algebra.smul_def,mul_one,z319 h,mul_zero] using hh
theorem ndDer (i : NcI n) :
    ∃ δ : NcE n →+ NcE n, z29 δ ∧
      (∀ y : z6 n, δ (z26 n y) = 0) ∧ δ (ncX i) = 1 ∧
      ∀ l, l ≠ i → δ (ncX l) = 0 := by
  let d : Derivation (z6 n) (NcR n) (NcR n) := MvPolynomial.pderiv i
  let D : NcR n →+ NcR n := d.toLinearMap.toAddMonoidHom
  have h : NaLaw D := by
    intro a b
    change d (a*b) = a*d b + d a*b
    rw [d.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
  obtain ⟨δ,hδ,hd⟩ := naDer (E := NcE n) D h
  refine ⟨δ,hδ,?_,?_,?_⟩
  · intro y
    rw [ncC,hd,show D (MvPolynomial.C y) = 0 from MvPolynomial.pderiv_C,map_zero]
  · rw [ncX,hd,show D (MvPolynomial.X i) = 1 from MvPolynomial.pderiv_X_self _,map_one]
  intro l hl
  rw [ncX,hd,show D (MvPolynomial.X l) = 0 from MvPolynomial.pderiv_X_of_ne hl,map_zero]
theorem z668 (A : z4 n) (j : ℕ) (i : Fin (z3 A))
    {δ : NcE n →+ NcE n} (h : z29 δ) (hz : ∀ y : z6 n, δ (z26 n y) = 0)
    (hi : δ (ncX (z68 A j i)) = 1) (hn : ∀ l, l ≠ z68 A j i → δ (ncX l) = 0) :
    δ (ncG A j) = z26 n (z95 A i) := by
  classical
  rw [ncG,map_sum,Finset.sum_eq_single i]
  · rw [h,hz,hi,mul_zero,zero_add,one_mul]
  · intro l _ hne
    have hh : z68 A j l ≠ z68 A j i := by simpa [z68] using hne
    rw [h,hz,hn _ hh,mul_zero,zero_mul,add_zero]
  simp
open scoped Classical in
theorem z729 (L : z14 n) (B : z4 n) (i : Fin (z3 B))
    {δ : NcE n →+ NcE n} (h : z29 δ) (hz : ∀ y : z6 n, δ (z26 n y) = 0)
    (hi : δ (ncX (z68 B (L.count B) i)) = 1)
    (hn : ∀ l, l ≠ z68 B (L.count B) i → δ (ncX l) = 0) :
    z126 (ncY L) δ := by
  apply z646 h (ndRat h)
  rintro _ (⟨l,rfl⟩|⟨A,j,hj,rfl⟩)
  · by_cases he : l = z68 B (L.count B) i
    · rw [he,hi]; exact one_mem _
    rw [hn l he]
    exact zero_mem _
  have he (l : Fin (z3 A)) : z68 A j l ≠ z68 B (L.count B) i := by
    intro eq
    have hab : A = B := congrArg Sigma.fst eq
    subst A
    have hh : j = L.count B := congrArg (fun z : NcI n => z.2.1) eq
    exact (Nat.ne_of_lt hj) hh
  have h0 : δ (ncG A j) = 0 := by
    rw [ncG,map_sum]
    exact Finset.sum_eq_zero (fun l _ => by rw [h,hz,hn _ (he _),mul_zero,zero_mul,add_zero])
  rw [h0]
  exact zero_mem _
theorem ndNext (X : H → z4 n) (L : z14 n) (B : z4 n)
    [Module.Finite ℚ B] : z404 X (z26 n) (ncY L) (ncY (B ::ₘ L)) B := by
  classical
  refine ⟨ncG B (L.count B),ncS B,?_,ncGMem _ _ _,z419 _ _,?_⟩
  · unfold ncY z497
    rw [z643,← nbAdj]
    congr 1
    ext x
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  refine ⟨(fun A => z26 n '' (A : Set (z6 n))),fun _ _ => rfl,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x ∈ ncS B from hx)
  obtain ⟨δ,h,hz,hi,hn⟩ := ndDer (z68 B (L.count B) i)
  refine ⟨δ,h,z729 L B i h hz hi hn,z668 _ _ i h hz hi hn,?_⟩
  rintro _ _ _ ⟨y,_,rfl⟩
  exact hz y
end
section
variable {n : ℕ}
abbrev NeQ (n : ℕ) := MvPolynomial (NcI n) ℚ
def z129 (n : ℕ) : NeQ n →+* NcE n :=
  (algebraMap (NcR n) (NcE n)).comp (MvPolynomial.map (algebraMap ℚ (z6 n)))
theorem neVar (i : NcI n) : z129 n (MvPolynomial.X i) = ncX i := by
  rw [z129,RingHom.comp_apply,MvPolynomial.map_X]
  rfl
theorem neFrac (z : NcE n) (hz : z ∈ ncY 0) :
    ∃ p q : NeQ n, z129 n q ≠ 0 ∧ z*z129 n q = z129 n p := by
  let φ := z129 n
  let P (y : NcE n) := ∃ p q : NeQ n, φ q ≠ 0 ∧ y*φ q = φ p
  have mem (p : NeQ n) : P (φ p) :=
    ⟨p,1,by rw [map_one]; exact one_ne_zero, by rw [map_one,mul_one]⟩
  refine IntermediateField.adjoin_induction ℚ (p := fun y _ => P y) ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ (⟨i,rfl⟩|⟨A,j,hj,rfl⟩)
    · rw [← neVar]; exact mem _
    simp at hj
  · intro a
    rw [← φ.toRatAlgHom.commutes a]
    exact mem _
  · rintro x y _ _ ⟨a,b,hb,ha⟩ ⟨c,t,ht,hc⟩
    refine ⟨a*t+c*b,b*t,by rw [map_mul]; exact mul_ne_zero hb ht,?_⟩
    rw [map_mul,map_add,map_mul,map_mul,← ha,← hc]
    ring
  · rintro x _ ⟨a,b,hb,ha⟩
    by_cases hx : x = 0
    · rw [hx,inv_zero,← map_zero φ]; exact mem _
    exact ⟨b,a,by rw [← ha]; exact mul_ne_zero hx hb,by rw [← ha,inv_mul_cancel_left₀ hx]⟩
  rintro x y _ _ ⟨a,b,hb,ha⟩ ⟨c,t,ht,hc⟩
  exact ⟨a*c,b*t,by rw [map_mul]; exact mul_ne_zero hb ht,
    by rw [map_mul,map_mul,← ha,← hc]; ring⟩
theorem neMany (s : Finset (NcE n)) (hs : ∀ x ∈ s, x ∈ ncY 0) :
    ∃ d : NeQ n, z129 n d ≠ 0 ∧ ∀ x ∈ s, ∃ a, x*z129 n d = z129 n a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by rw [map_one]; exact one_ne_zero,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,b,hb,ha⟩ := neFrac x (hs x (Finset.mem_insert_self _ _))
    obtain ⟨d,hd,hp⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    refine ⟨b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨a*d,by rw [map_mul,map_mul,← ha,mul_assoc]⟩
    obtain ⟨c,hc⟩ := hp _ hy
    exact ⟨c*b,by rw [map_mul,map_mul,← hc,mul_comm (z129 n b),mul_assoc]⟩
theorem z727 {t : ℕ} (u : Fin t → z6 n) (hu : LinearIndependent ℚ u)
    (a : Fin t → NeQ n) (h : ∑ i, z26 n (u i) * z129 n (a i) = 0)
    (i : Fin t) : a i = 0 := by
  let φ := algebraMap ℚ (z6 n)
  have hz : ∑ i, MvPolynomial.C (u i) * MvPolynomial.map φ (a i) = 0 := by
    apply IsFractionRing.injective (NcR n) (NcE n)
    rw [map_sum,map_zero]
    simp only [map_mul]
    exact h
  apply MvPolynomial.ext
  intro m
  have hm := congrArg (MvPolynomial.coeff m) hz
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,
    MvPolynomial.coeff_zero] at hm
  have hs : ∑ j, MvPolynomial.coeff m (a j) • u j = 0 := by
    rw [← hm]
    exact Finset.sum_congr rfl (fun j _ => by rw [Algebra.smul_def,mul_comm])
  rw [MvPolynomial.coeff_zero]
  exact Fintype.linearIndependent_iff.mp hu _ hs i
theorem z389 {t : ℕ} (u : Fin t → z6 n) (hu : LinearIndependent ℚ u) :
    LinearIndependent (ncY (0 : z14 n)) (z26 n ∘ u) := by
  classical
  let K := ncY (0 : z14 n)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let y := fun i => (c i : NcE n)
  obtain ⟨d,hd,hp⟩ := neMany (Finset.univ.image y) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (c i).property)
  choose a ha using fun i => hp (y i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hsum : ∑ i, z26 n (u i) * z129 n (a i) = 0 := by
    rw [← zero_mul (z129 n d),← hc,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ha]
    change z26 n (u i) * (y i * z129 n d) = y i * z26 n (u i) * z129 n d
    ring
  intro i
  have hi := ha i
  rw [z727 u hu a hsum i,map_zero] at hi
  exact Subtype.ext ((mul_eq_zero.mp hi).resolve_right hd)
theorem z725 (A : z4 n) [Module.Finite ℚ A] :
    z3 (myP (ncY (0 : z14 n)) (z26 n) A) = z3 A := by
  let K := ncY (0 : z14 n)
  let b := Module.finBasis ℚ A
  let u := fun i => (b i).val
  have hu : LinearIndependent ℚ u := b.linearIndependent.map' A.subtype
    (LinearMap.ker_eq_bot.mpr A.subtype_injective)
  have hi := z389 u hu
  have he : (ncS A : Set (NcE n)) = Set.range (z26 n ∘ u) := by
    classical
    ext x
    simp [ncS,z251,u,b,Function.comp_def]
  rw [← z419,he]
  exact (finrank_span_eq_card hi).trans (Fintype.card_fin _)
end
section
variable {n : ℕ}
abbrev z72 (n : ℕ) := z6 n ≃ₐ[ℚ] z6 n
def z21 (e : z72 n) (A : z4 n) : z4 n :=
  A.map e.toLinearEquiv.toLinearMap
theorem z342 (e : z72 n) (A : z4 n) : z21 e.symm (z21 e A) = A := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change e.symm (e x) ∈ A
    rwa [e.symm_apply_apply]
  intro x hx
  exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩
theorem nfInj (e : z72 n) : Function.Injective (z21 e) :=
  Function.LeftInverse.injective (z342 e)
theorem nfMem (e : z72 n) (A : z4 n) {x : z6 n} (hx : x ∈ z21 e A) :
    e.symm x ∈ A := by
  obtain ⟨y,hy,rfl⟩ := hx
  change e.symm (e y) ∈ A
  rwa [e.symm_apply_apply]
theorem nfPow (e : z72 n) (A : z4 n) (j : ℕ) :
    z21 e (A^j) = z21 e A ^ j := Submodule.map_pow A e.toAlgHom j
theorem nfXLe (ρ : H →* z33 n) (v : Finset (z6 n)) (g a : H) :
    mdX ρ v (g*a) ≤ z21 ((ρ g).restrictScalars ℚ) (mdX ρ v a) := by
  apply sup_le
  · exact Submodule.one_le.mpr
      ⟨1,Submodule.one_le.mp (show 1 ≤ mdX ρ v a from le_sup_left),map_one (ρ g)⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  rw [map_mul]
  exact ⟨_,z238 ρ v a x,rfl⟩
theorem nfX (ρ : H →* z33 n) (v : Finset (z6 n)) (g a : H) :
    z21 ((ρ g).restrictScalars ℚ) (mdX ρ v a) = mdX ρ v (g*a) := by
  apply le_antisymm _ (nfXLe ρ v g a)
  have hl := nfXLe ρ v g⁻¹ (g*a)
  rw [inv_mul_cancel_left,map_inv] at hl
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := hl hx
  change (ρ g).symm y = x at he
  change ρ g x ∈ _
  rwa [← he,AlgEquiv.apply_symm_apply]
theorem z315 (A : z4 n) (i : Fin (z3 A)) : Module.Finite ℚ A := by
  by_contra hn
  have h := i.isLt
  change i.val < Module.finrank ℚ A at h
  rw [Module.finrank_of_not_finite hn] at h
  exact Nat.not_lt_zero _ h
theorem z365 (A : z4 n) (i : Fin (z3 A)) :
    ∃ w : z6 n →ₗ[ℚ] ℚ, ∀ x : A, w x = (by
      have := z315 A i
      exact (Module.finBasis ℚ A).repr x i : ℚ) := by
  have := z315 A i
  obtain ⟨w,hw⟩ := LinearMap.exists_extend ((Module.finBasis ℚ A).coord i)
  exact ⟨w,fun x => DFunLike.congr_fun hw x⟩
def z91 (A : z4 n) (i : Fin (z3 A)) :=
  Classical.choose (z365 A i)
theorem z508 (A : z4 n) [Module.Finite ℚ A] (i : Fin (z3 A))
    (x : A) : z91 A i x = (Module.finBasis ℚ A).repr x i :=
  (Classical.choose_spec (z365 A i)) x
theorem z633 (A : z4 n) (i j : Fin (z3 A)) :
    z91 A i (z95 A j) = if j = i then 1 else 0 := by
  have := z315 A i
  rw [z251,z508,Module.Basis.repr_self,Finsupp.single_apply]
theorem z406 (A : z4 n) [Module.Finite ℚ A] {x : z6 n} (hx : x ∈ A) :
    ∑ i, z91 A i x • z95 A i = x := by
  let b := Module.finBasis ℚ A
  have he (i : Fin (z3 A)) : z91 A i x = b.repr ⟨x,hx⟩ i :=
    z508 A i ⟨x,hx⟩
  simp only [he,z251]
  exact (map_sum A.subtype (fun i => b.repr ⟨x,hx⟩ i • b i) Finset.univ).symm.trans
    (congrArg A.subtype (b.sum_repr ⟨x,hx⟩))
end
section
variable {n : ℕ}
def z201 (A : z4 n) (j : ℕ) (w : z6 n →ₗ[ℚ] ℚ) : NcR n :=
  ∑ i, w (z95 A i) • (MvPolynomial.X (z68 A j i) : NcR n)
def ngSub (e : z72 n) (l : NcI n) : NcR n :=
  z201 (z21 e l.1) l.2.1 ((z91 l.1 l.2.2).comp e.symm.toLinearEquiv.toLinearMap)
def z192 (e : z72 n) : NcR n →+* NcR n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp e.toRingEquiv.toRingHom) (ngSub e)
theorem ngC (e : z72 n) (x : z6 n) :
    z192 e (MvPolynomial.C x) = MvPolynomial.C (e x) :=
  MvPolynomial.eval₂Hom_C _ _ _
theorem ngX (e : z72 n) (A : z4 n) (j : ℕ) (i : Fin (z3 A)) :
    z192 e (MvPolynomial.X (z68 A j i)) =
      z201 (z21 e A) j ((z91 A i).comp e.symm.toLinearEquiv.toLinearMap) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem z659 (A : z4 n) (j : ℕ) (i : Fin (z3 A)) :
    z201 A j (z91 A i) = MvPolynomial.X (z68 A j i) := by
  simp [z201,z633,ite_smul]
theorem z408 (e : z72 n) (A : z4 n) (i : Fin (z3 (z21 e A))) :
    Module.Finite ℚ A := by
  have h : 0 < z3 (z21 e A) := Nat.zero_lt_of_lt i.isLt
  have he : z3 (z21 e A) = z3 A := e.toLinearEquiv.finrank_map_eq A
  exact Module.finite_of_finrank_pos (h.trans_eq he)
theorem z642 (e : z72 n) (A : z4 n) (j : ℕ) (w : z6 n →ₗ[ℚ] ℚ) :
    z192 e (z201 A j w) =
      z201 (z21 e A) j (w.comp e.symm.toLinearEquiv.toLinearMap) := by
  simp only [z201,map_sum,map_rat_smul,ngX,LinearMap.comp_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have := z408 e A i
  let x := e.symm (z95 (z21 e A) i)
  have hx : x ∈ A := nfMem e A (ncMem _ i)
  have he : ∑ k, w (z95 A k) * z91 A k x = w x := by
    have hm := congrArg w (z406 A hx)
    rw [map_sum] at hm
    refine Eq.trans (Finset.sum_congr rfl ?_) hm
    intro k _
    rw [map_smul,smul_eq_mul,mul_comm]
  simp only [smul_smul,← Finset.sum_smul]
  exact congrArg (fun c : ℚ => c • (MvPolynomial.X (z68 (z21 e A) j i) : NcR n)) he
theorem ngInv (e : z72 n) :
    (z192 e.symm).comp (z192 e) = RingHom.id (NcR n) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,ngC,ngC,e.symm_apply_apply,RingHom.id_apply]
  rintro ⟨A,j,i⟩
  change z192 e.symm (z192 e (MvPolynomial.X (z68 A j i))) = _
  rw [ngX,z642,z342]
  have he : ((z91 A i).comp e.symm.toLinearEquiv.toLinearMap).comp
      e.symm.symm.toLinearEquiv.toLinearMap = z91 A i := by
    apply LinearMap.ext
    intro x
    change z91 A i (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  rw [he,z659]
  rfl
def z751 (e : z72 n) : NcR n ≃+* NcR n :=
  RingEquiv.ofRingHom (z192 e) (z192 e.symm) (ngInv e.symm) (ngInv e)
def z61 (e : z72 n) : NcE n ≃+* NcE n :=
  IsFractionRing.ringEquivOfRingEquiv (z751 e)
theorem z618 (e : z72 n) (x : z6 n) :
    z61 e (z26 n x) = z26 n (e x) := by
  rw [ncC,ncC,z61,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg (algebraMap (NcR n) (NcE n)) (ngC e x)
theorem z559 (e : z72 n) (x : NcE n) : z61 e.symm (z61 e x) = x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (NcR n) x
  have he (p : NcR n) : z61 e.symm (z61 e (algebraMap (NcR n) (NcE n) p)) =
      algebraMap (NcR n) (NcE n) p := by
    rw [z61,z61,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (algebraMap (NcR n) (NcE n)) (DFunLike.congr_fun (ngInv e) p)
  rw [map_div₀,map_div₀,he,he]
theorem z492 (e : z72 n) (A : z4 n) (j : ℕ) (i : Fin (z3 A)) :
    z61 e (ncX (z68 A j i)) =
      ∑ k, z91 A i (e.symm (z95 (z21 e A) k)) • ncX (z68 (z21 e A) j k) := by
  rw [ncX,z61,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (NcR n) (NcE n) (z192 e (MvPolynomial.X (z68 A j i))) = _
  rw [ngX,z201,map_sum]
  exact Finset.sum_congr rfl (fun k _ => map_rat_smul _ _ _)
theorem ngG (e : z72 n) (A : z4 n) (j : ℕ) :
    z61 e (ncG A j) = ncG (z21 e A) j := by
  rw [ncG,ncG,map_sum]
  simp only [map_mul,z492,z618,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have := z408 e A i
  let x := e.symm (z95 (z21 e A) i)
  have hx : x ∈ A := nfMem e A (ncMem _ i)
  have he := congrArg (fun y => z26 n (e y)) (z406 A hx)
  change z26 n (e (∑ k, z91 A k x • z95 A k)) =
    z26 n (e (e.symm (z95 (z21 e A) i))) at he
  simp only [map_sum,map_rat_smul,e.apply_symm_apply] at he
  simp only [smul_mul_assoc,← mul_smul_comm,← Finset.mul_sum]
  exact congrArg (fun y => ncX (z68 (z21 e A) j i) * y) he
end
section
variable {n : ℕ}
theorem z726 (e : z72 n) (L : z14 n) (x : NcE n) (hx : x ∈ ncY L) :
    z61 e x ∈ ncY (L.map (z21 e)) := by
  classical
  let M := L.map (z21 e)
  let K := ncY M
  refine IntermediateField.adjoin_induction ℚ (p := fun y _ => z61 e y ∈ K)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ (⟨⟨A,j,i⟩,rfl⟩|⟨A,j,hj,rfl⟩)
    · change z61 e (ncX (z68 A j i)) ∈ _
      rw [z492]
      apply K.sum_mem
      intro k _
      let z : K := ⟨ncX (z68 (z21 e A) j k),z572 _ _⟩
      let a := z91 A i (e.symm (z95 (z21 e A) k))
      have he := map_rat_smul K.val a z
      exact (show K.val (a • z) ∈ K from (a • z).property) |> fun hz => he ▸ hz
    rw [ngG]
    have hm : j < M.count (z21 e A) := by
      rw [show M = L.map (z21 e) from rfl,
        Multiset.count_map_eq_count' _ _ (nfInj e)]
      exact hj
    exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨_,_,hm,rfl⟩)
  · intro a
    have he := (z61 e).toRingHom.toRatAlgHom.commutes a
    exact (show z61 e (algebraMap ℚ (NcE n) a) = algebraMap ℚ (NcE n) a from he).symm ▸
      K.algebraMap_mem a
  · intro y z _ _ hy hz
    rw [map_add]
    exact K.add_mem hy hz
  · intro y _ hy
    rw [map_inv₀]
    exact K.inv_mem hy
  intro y z _ _ hy hz
  rw [map_mul]
  exact K.mul_mem hy hz
theorem z575 (e : z72 n) (L : z14 n) :
    (L.map (z21 e)).map (z21 e.symm) = L := by
  rw [Multiset.map_map,show z21 e.symm ∘ z21 e = id from funext (z342 e)]
  simp
theorem z548 (e : z72 n) (L : z14 n) (x : NcE n)
    (hx : x ∈ ncY (L.map (z21 e))) : (z61 e).symm x ∈ ncY L := by
  have hm := z726 e.symm _ _ hx
  rw [z575] at hm
  have he : z61 e.symm x = (z61 e).symm x := by
    simpa using z559 e ((z61 e).symm x)
  rwa [he] at hm
theorem z670 {E : Type} [Field E] [CharZero E]
    (K M : IntermediateField ℚ E) (e : E ≃+* E)
    (he : ∀ z ∈ M, e.symm z ∈ K) (s t : Set E)
    (hs : ∀ x ∈ s, e x ∈ t)
    [Module.Finite K ↥(Submodule.span K s)] [Module.Finite M ↥(Submodule.span M t)] :
    z3 (Submodule.span K s) ≤ z3 (Submodule.span M t) := by
  obtain ⟨u,hu,hmem⟩ := z511 s (show Submodule.span K s = Submodule.span K s from rfl)
  let W := Submodule.span M t
  let v := fun i => (⟨e (u i),Submodule.subset_span (hs _ (hmem i))⟩ : W)
  have hi : LinearIndependent M (e ∘ u) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    let b := fun i => (⟨e.symm (a i),he _ (a i).property⟩ : K)
    have hb : ∑ i, b i • u i = 0 := by
      have hz := congrArg e.symm ha
      rw [map_sum,map_zero] at hz
      apply Eq.trans _ hz
      apply Finset.sum_congr rfl
      intro i _
      change e.symm (a i) * u i = e.symm ((a i : E) * e (u i))
      rw [map_mul,e.symm_apply_apply]
    intro i
    have hz := Fintype.linearIndependent_iff.mp hu b hb i
    apply Subtype.ext
    apply e.symm.injective
    change e.symm (a i : E) = e.symm 0
    rw [map_zero]
    exact congrArg Subtype.val hz
  have hl : LinearIndependent M v := LinearIndependent.of_comp W.subtype hi
  simpa only [Fintype.card_fin] using hl.fintype_card_le_finrank
theorem nhFin (L : z14 n) (A : z4 n) [Module.Finite ℚ A] :
    Module.Finite (ncY L) ↥(myP (ncY L) (z26 n) A) := by
  rw [← z419]
  exact Module.Finite.span_of_finite _ (Finset.finite_toSet _)
theorem z447 (e : z72 n) (L : z14 n) (A : z4 n) [Module.Finite ℚ A] :
    z3 (myP (ncY L) (z26 n) A) ≤
    z3 (myP (ncY (L.map (z21 e))) (z26 n) (z21 e A)) := by
  have : Module.Finite ℚ ↥(z21 e A) := by unfold z21; infer_instance
  have h1 := nhFin L A
  have h2 := nhFin (L.map (z21 e)) (z21 e A)
  unfold myP at h1 h2 ⊢
  apply z670 _ _ (z61 e) (z548 e L)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨e x,⟨x,hx,rfl⟩,(z618 e x).symm⟩
theorem nhRank (e : z72 n) (L : z14 n) (A : z4 n) [Module.Finite ℚ A] :
    z3 (myP (ncY (L.map (z21 e))) (z26 n) (z21 e A)) =
    z3 (myP (ncY L) (z26 n) A) := by
  have : Module.Finite ℚ ↥(z21 e A) := by unfold z21; infer_instance
  have hr := z447 e.symm (L.map (z21 e)) (z21 e A)
  rw [z575,z342] at hr
  exact le_antisymm hr (z447 e L A)
theorem nhInv (ρ : H →* z33 n) (v : Finset (z6 n))
    {b : ℕ} (x : Fin b → H) (g : H) (j : ℕ) :
    z3 (myP (ncY (z25 fun i => mdX ρ v (g*x i))) (z26 n) (mdX ρ v g ^ j)) =
    z3 (myP (ncY (z25 (mdX ρ v ∘ x))) (z26 n) (mdX ρ v 1 ^ j)) := by
  let e := (ρ g).restrictScalars ℚ
  have he : (z25 (mdX ρ v ∘ x)).map (z21 e) =
      z25 (fun i => mdX ρ v (g*x i)) := by
    rw [z25,z25,Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => nfX ρ v g (x i))
  have hf : z21 e (mdX ρ v 1 ^ j) = mdX ρ v g ^ j := by
    rw [nfPow,show z21 e (mdX ρ v 1) = _ from nfX ρ v g 1,mul_one]
  have := z286 ρ v 1
  have := z65 (mdX ρ v 1) j
  have hi := nhRank e (z25 (mdX ρ v ∘ x)) (mdX ρ v 1 ^ j)
  rw [he,hf] at hi
  exact hi
theorem z691 (ρ : H →* z33 n) (v : Finset (z6 n)) (p : z22 (mdX ρ v)) :
    z252 (mdX ρ v) (z135 (z26 n) ncY) := by
  have hf (A : z4 n) (ha : z5 (mdX ρ v) A) : Module.Finite ℚ A := by
    have := p.fin
    exact z75 (z140 (p.one 1) (p.cmp 1) ha)
  apply z661 p (z26 n) ncY _ (nhInv ρ v)
  · intro L B _ hb
    have := hf _ hb.1
    exact ndNext _ _ _
  intro A ha
  have := hf A ha
  exact z725 A
end
theorem z451 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n))
    (hv : z93 ρ v) :
    ∃ (b : ℕ) (_ : 0 < b) (D : z53 b), z32 D ∧
      ∃ A : ℕ, ∀ (S : Set H) (M : ℕ), (∀ g ∈ S, z60 D g ≤ (M : ℝ)) →
        Fits ρ v S (A * M ^ b) := by
  apply z385 ρ v hv
  intro p
  exact ⟨_,msCuts p (z691 ρ v p)⟩
abbrev z9 := List H → ℝ
structure z180 (s : Set z9) (o : List H) (T : z9 → z9) : Prop where
  compact : IsCompact s
  ne : s.Nonempty
  norm : ∀ x ∈ s, x o = 1
  blend : ∀ x ∈ s, ∀ y ∈ s, ∀ c : ℝ, 0 ≤ c →
    (fun l => (x l + c * y l) / (1 + c)) ∈ s
  act : ∀ x ∈ s, 0 < T x o ∧ (fun l => T x l / T x o) ∈ s
  cont : Continuous T
  linear : ∀ (x y : z9) (c : ℝ) (l : List H),
    T (fun i => (x i + c * y i) / (1 + c)) l = (T x l + c * T y l) / (1 + c)
def pgSol (s : Set z9) (_o : List H) (T : z9 → z9) (q : ℝ) : Prop :=
  ∀ y ∈ s, ∃ x ∈ s, ∃ r : ℝ, 0 ≤ r ∧ ∀ l, x l = q * T x l + r * y l
theorem z576 {s : Set z9} {o : List H} {T : z9 → z9}
    (h : z180 s o T) {q d : ℝ} (hq : 0 ≤ q) (hd : 0 < d)
    (hs : ∀ y ∈ s, ∃ x ∈ s, ∃ r : ℝ, d * T x o < r ∧
      ∀ l, x l = q * T x l + r * y l) :
    pgSol s o T (q + d) := by
  intro y hy
  let a := q + d
  let R (p : (z9 × z9) × ℝ) := 1 + p.2 - a * T p.1.1 o
  let K := ((s ×ˢ s) ×ˢ Set.Icc (0 : ℝ) 1) ∩
    {p : (z9 × z9) × ℝ | 0 ≤ R p ∧
      ∀ l, p.1.1 l + p.2 * p.1.2 l = a * T p.1.1 l + R p * y l}
  have ht := h.cont
  have hK : IsCompact K := by
    refine ((h.compact.prod h.compact).prod isCompact_Icc).inter_right ?_
    have cr : Continuous R := by unfold R; fun_prop
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_le continuous_const cr) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_eq (by fun_prop) (by fun_prop)
  have mk (x z : z9) (hx : x ∈ s) (hz : z ∈ s) (e r : ℝ)
      (he : 0 ≤ e) (he' : e ≤ 1) (hr : 0 ≤ r)
      (heq : ∀ l, x l + e * z l = a * T x l + r * y l) :
      ((x, z), e) ∈ K := by
    have er := heq o
    rw [h.norm _ hx, h.norm _ hz, h.norm _ hy] at er
    have rr : R ((x, z), e) = r := by change 1 + e - a * T x o = r; linarith
    refine ⟨⟨⟨hx, hz⟩, he, he'⟩, ?_, ?_⟩
    · rw [rr]; exact hr
    · rw [rr]; exact heq
  have ne : K.Nonempty := by
    obtain ⟨x, hx, r, hr, eq⟩ := hs y hy
    obtain ⟨hp, ha⟩ := h.act _ hx
    have he := eq o
    rw [h.norm _ hx, h.norm _ hy] at he
    have hr0 := mul_pos hd hp
    by_cases hle : d * T x o ≤ 1
    · refine ⟨_, mk x _ hx ha (d * T x o) r hr0.le hle (hr0.trans hr).le ?_⟩
      intro l
      dsimp only [a]
      rw [eq l]
      field_simp
      ring
    · exfalso; linarith [mul_nonneg hq hp.le]
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ne continuous_snd.continuousOn
  rcases p with ⟨⟨x,z⟩,e⟩
  obtain ⟨⟨⟨hx,hz⟩,he,he'⟩,hr,eq⟩ := hp
  let r := R ((x,z),e)
  change ∀ l, x l + e * z l = a * T x l + r * y l at eq
  change 0 ≤ e at he
  rcases he.eq_or_lt with hzero | hpos
  · refine ⟨x,hx,r,hr,fun l => ?_⟩
    simpa only [← hzero, zero_mul, add_zero] using eq l
  obtain ⟨w,hw,b,hb,ew⟩ := hs z hz
  obtain ⟨hw0, hw'⟩ := h.act _ hw
  have hb0 := (mul_pos hd hw0).trans hb
  let c := e / b
  have hc : 0 < c := div_pos hpos hb0
  have hc1 : 0 < 1 + c := by positivity
  have hcb : c * b = e := div_mul_cancel₀ _ hb0.ne'
  let f := c * d * T w o / (1 + c)
  have hf : f < e := by
    apply (div_lt_iff₀ hc1).mpr
    nlinarith [mul_lt_mul_of_pos_left hb hc, mul_pos hpos hc]
  have hf' : 0 ≤ f := by unfold f; positivity
  exfalso
  refine hf.not_ge (hmin (mk _ _ (h.blend x hx w hw c hc.le) hw' f (r / (1+c))
    hf' (hf.le.trans he') (div_nonneg hr hc1.le) ?_))
  intro l
  rw [h.linear]
  dsimp only [f, a] at *
  field_simp
  linear_combination (eq l) + c * (ew l) + (z l) * hcb
theorem z504 {s : Set z9} {o : List H} {T : z9 → z9}
    (h : z180 s o T) : ∃ x ∈ s, ∀ l, T x l = T x o * x l := by
  have ht := h.cont
  obtain ⟨x₀,h₀,hmin⟩ := h.compact.exists_isMinOn h.ne
    (show ContinuousOn (fun x => T x o) s from (by fun_prop : Continuous (fun x => T x o)).continuousOn)
  have hpos := (h.act x₀ h₀).1
  let M := 1 / T x₀ o
  have hM : 0 < M := by unfold M; positivity
  let R (p : (z9 × z9) × ℝ) : ℝ := 1 - p.2 * T p.1.1 o
  let K := ((s ×ˢ s) ×ˢ Set.Icc (0 : ℝ) M) ∩
    {p : (z9 × z9) × ℝ | 0 ≤ R p ∧
      ∀ l, p.1.1 l = p.2 * T p.1.1 l + R p * p.1.2 l}
  have cr : Continuous R := by unfold R; fun_prop
  have hK : IsCompact K := by
    refine ((h.compact.prod h.compact).prod isCompact_Icc).inter_right ?_
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_le continuous_const cr) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_eq (by fun_prop) (by fun_prop)
  have ne : K.Nonempty := by
    refine ⟨((x₀,x₀),0), ⟨⟨h₀,h₀⟩,le_rfl,hM.le⟩, ?_⟩
    simp [R]
  obtain ⟨p,hp,hbest⟩ := hK.exists_isMinOn ne
    (cr.continuousOn.div (show Continuous (fun p : (z9 × z9) × ℝ => T p.1.1 o)
      from by fun_prop).continuousOn (fun z hz => (h.act _ hz.1.1.1).1.ne'))
  rcases hp.2.1.eq_or_lt with he | he
  · refine ⟨p.1.1,hp.1.1.1,fun l => ?_⟩
    have h1 := hp.2.2 l
    rw [← he, zero_mul, add_zero] at h1
    unfold R at he
    rw [h1]
    linear_combination -(T p.1.1 l) * he
  let d := R p / T p.1.1 o / 2
  have htp := (h.act _ hp.1.1.1).1
  have hd : 0 < d := by unfold d; positivity
  have bound (q : ℝ) (hq : 0 ≤ q) (hs : pgSol s o T q) : q ≤ M := by
    obtain ⟨x,hx,r,hr,eq⟩ := hs x₀ h₀
    have h1 := eq o
    rw [h.norm x hx,h.norm x₀ h₀] at h1
    apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left (hmin hx) hq).trans (by linarith)
  have all (n : ℕ) : pgSol s o T (n * d) := by
    induction n with
    | zero =>
      intro y hy
      exact ⟨y,hy,1,zero_le_one,fun l => by simp⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have hq : 0 ≤ (n : ℝ) * d := by positivity
      apply z576 h hq hd
      intro y hy
      obtain ⟨x,hx,r,hr,eq⟩ := ih y hy
      have h1 := eq o
      rw [h.norm x hx,h.norm y hy] at h1
      have hr' : R ((x,y),n*d) = r := by change 1 - n*d*T x o = r; linarith
      have mem : ((x,y),n*d) ∈ K := by
        refine ⟨⟨⟨hx,hy⟩,hq,bound _ hq ih⟩,?_,?_⟩
        · rw [hr']; exact hr
        · rw [hr']; exact eq
      have hh : R p / T p.1.1 o ≤ R ((x,y),n*d) / T x o := hbest mem
      rw [hr'] at hh
      refine ⟨x,hx,r,?_,eq⟩
      apply (lt_div_iff₀ (h.act x hx).1).mp
      unfold d at *
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (M / d)
  exact False.elim (((div_lt_iff₀ hd).mp hn).not_ge (bound _ (by positivity) (all n)))
def pgT (g : H) (x : z9) : z9 := fun l => x (l.map (g * ·))
theorem z205 (g h : H) (x : z9) (l : List H) :
    pgT (g * h) x l = pgT h (pgT g x) l := by
  simp [pgT, List.map_map, Function.comp_def, mul_assoc]
theorem pgTc (g : H) : Continuous (pgT g) := by
  unfold pgT
  fun_prop
def z197 (o : List H) (g : H) : Set z9 :=
  {x | ∀ l, pgT g x l = pgT g x o * x l}
theorem z302 (o : List H) (g : H) : IsClosed (z197 o g) := by
  unfold z197 pgT
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_eq (by fun_prop) (by fun_prop)
theorem pgComm {s : Set z9} {o : List H} {g h : H}
    (hg : z180 s o (pgT g)) (hh : z180 s o (pgT h))
    (prop : ∃ c : ℝ, ∀ x ∈ s, ∀ l, pgT g (pgT h x) l = c * pgT h (pgT g x) l) :
    ∀ x ∈ s, ∀ l, pgT g (pgT h x) l = pgT h (pgT g x) l := by
  obtain ⟨c,hc⟩ := prop
  let K := s ∩ z197 o g
  have hk : IsCompact K := hg.compact.inter_right (z302 _ _)
  obtain ⟨y,hy,ey⟩ := z504 hg
  have hn : K.Nonempty := ⟨y,hy,ey⟩
  have ct : ContinuousOn (fun x => pgT g x o) K :=
    ((continuous_apply o).comp (pgTc g)).continuousOn
  have action (x : z9) (hx : x ∈ K) :
      ∃ z ∈ K, pgT g z o = c * pgT g x o := by
    obtain ⟨ht,ha⟩ := hh.act x hx.1
    let z := fun l => pgT h x l / pgT h x o
    have hz (l) : pgT g z l = c * pgT g x o * z l := by
      change pgT g (pgT h x) l / pgT h x o =
        c * pgT g x o * (pgT h x l / pgT h x o)
      rw [hc _ hx.1, show pgT h (pgT g x) l = pgT g x o * pgT h x l from hx.2 _]
      ring
    have he : pgT g z o = c * pgT g x o := by rw [hz, hg.norm z ha, mul_one]
    exact ⟨z,⟨ha,fun l => by rw [he]; exact hz l⟩,he⟩
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn hn ct
  obtain ⟨v,hv,hmax⟩ := hk.exists_isMaxOn hn ct
  obtain ⟨w,hw,ew⟩ := action u hu
  obtain ⟨z,hz,ez⟩ := action v hv
  have e1 : pgT g u o ≤ pgT g w o := hmin hw
  have e2 : pgT g z o ≤ pgT g v o := hmax hz
  rw [ew] at e1
  rw [ez] at e2
  have eq : c = 1 := by
    apply le_antisymm
    · exact le_of_mul_le_mul_right (by rwa [one_mul]) (hg.act v hv.1).1
    · exact le_of_mul_le_mul_right (by rwa [one_mul]) (hg.act u hu.1).1
  exact fun x hx l => by rw [hc x hx, eq, one_mul]
theorem z458 {s : Set z9} {o : List H} (M : Subgroup H)
    (hs : ∀ g ∈ M, z180 s o (pgT g))
    (comm : ∀ g ∈ M, ∀ h ∈ M,
      ∃ c : ℝ, ∀ x ∈ s, ∀ l, pgT g (pgT h x) l = c * pgT h (pgT g x) l) :
    ∃ x ∈ s, ∀ g ∈ M, x ∈ z197 o g := by
  classical
  have aux (t : Finset M) (u : Set z9) (hu : u ⊆ s)
      (ha : ∀ g ∈ M, z180 u o (pgT g)) :
      ∃ x ∈ u, ∀ g ∈ t, x ∈ z197 o g.val := by
    induction t using Finset.induction_on generalizing u with
    | empty =>
      obtain ⟨x,hx⟩ := (ha 1 M.one_mem).ne
      exact ⟨x,hx,by simp⟩
    | @insert g t _ ih =>
      obtain ⟨y,hy,ey⟩ := z504 (ha g g.property)
      let r := pgT g y o
      let v := u ∩ {x | ∀ l, pgT g x l = r * x l}
      have hv : ∀ h ∈ M, z180 v o (pgT h) := by
        intro h hm
        have hb := ha h hm
        refine ⟨hb.compact.inter_right ?_,⟨y,hy,ey⟩,fun x hx => hb.norm x hx.1,
          ?_,?_, hb.cont,hb.linear⟩
        · simp only [Set.ofPred_forall]
          unfold pgT
          exact isClosed_iInter fun l => isClosed_eq (by fun_prop) (by fun_prop)
        · intro x hx z hz c hc
          refine ⟨hb.blend x hx.1 z hz.1 c hc,fun l => ?_⟩
          rw [(ha g g.property).linear,hx.2 l,hz.2 l]
          ring
        · intro x hx
          obtain ⟨hp,hw⟩ := hb.act _ hx.1
          refine ⟨hp,hw,fun l => ?_⟩
          change pgT g (pgT h x) l / pgT h x o = r * (pgT h x l / pgT h x o)
          rw [pgComm (hs g g.property) (hs h hm) (comm g g.property h hm) x (hu hx.1),
            show pgT h (pgT g x) l = r * pgT h x l from hx.2 _]
          ring
      obtain ⟨x,hx,fx⟩ := ih v (fun _ hx => hu hx.1) hv
      refine ⟨x,hx.1,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi'
      · intro l
        rw [hx.2 o, (ha 1 M.one_mem).norm x hx.1, mul_one]
        exact hx.2 l
      · exact fx i hi'
  have hc := (hs 1 M.one_mem).compact
  by_contra! hn
  have empty : s ∩ ⋂ (g : M), z197 o g.val = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hf⟩
    obtain ⟨g,hg,hng⟩ := hn x hx
    exact hng (Set.mem_iInter.mp hf ⟨g,hg⟩)
  obtain ⟨t,ht⟩ := hc.elim_finite_subfamily_closed
    (fun g : M => z197 o g.val) (fun _ => z302 _ _) empty
  obtain ⟨x,hx,hf⟩ := aux t s Set.Subset.rfl hs
  exact Set.notMem_empty x (ht ▸ (show x ∈ s ∩ ⋂ g ∈ t, z197 o g.val from
    ⟨hx,Set.mem_iInter₂.mpr hf⟩))
def pgO (n : ℕ) : List H := List.replicate n 1
structure z15 (n : ℕ) (D : z9) : Prop where
  norm : D (pgO n) = 1
  pos : ∀ l, l.length = n → 0 < D l
  zero : ∀ l, l.length ≠ n → D l = 0
  perm : ∀ {l k}, List.Perm l k → D l = D k
  cmp : ∀ a b, ∃ c : ℝ, 0 < c ∧ ∀ l, D (a :: l) ≤ c * D (b :: l)
def z107 (D : z9) (a : H) : z9 := fun l => D (a :: l)
inductive z97 (D : z9) : z9 → Prop
  | atom (a : H) : z97 D (z107 D a)
  | add {x y} : z97 D x → z97 D y → z97 D (fun l => x l + y l)
  | mul (c : ℝ) {x} : 0 < c → z97 D x → z97 D (fun l => c * x l)
def z70 (D : z9) := closure {x | z97 D x}
def z151 (n : ℕ) (D : z9) := z70 D ∩ {x | x (pgO n) = 1}
theorem z218 (D : z9) : IsClosed (z70 D) := isClosed_closure
theorem pgOn {D x : z9} (hx : x ∈ z70 D) {P : z9 → Prop}
    (hp : IsClosed {z | P z}) (h : ∀ z, z97 D z → P z) : P x :=
  (closure_minimal (fun z hz => h z hz) hp : z70 D ⊆ {z | P z}) hx
theorem pgMul {D x : z9} (hx : x ∈ z70 D) {c : ℝ} (hc : 0 < c) :
    (fun l => c * x l) ∈ z70 D := by
  refine pgOn hx (P := fun z => (fun l => c * z l) ∈ z70 D)
    ((z218 D).preimage (show Continuous (fun z : z9 => fun l => c * z l) by fun_prop))
    (fun z hz => subset_closure (show z97 D _ from .mul c hc hz))
theorem pgAdd {D x y : z9} (hx : x ∈ z70 D) (hy : y ∈ z70 D) :
    (fun l => x l + y l) ∈ z70 D := by
  refine pgOn hx (P := fun z => (fun l => z l + y l) ∈ z70 D)
    ((z218 D).preimage (show Continuous (fun z : z9 => fun l => z l + y l) by fun_prop)) ?_
  intro z hz
  refine pgOn hy (P := fun w => (fun l => z l + w l) ∈ z70 D)
    ((z218 D).preimage (show Continuous (fun w : z9 => fun l => z l + w l) by fun_prop))
    (fun w hw => subset_closure (show z97 D _ from .add hz hw))
theorem pgDiv {D x : z9} (hx : x ∈ z70 D) {c : ℝ} (hc : 0 < c) :
    (fun l => x l / c) ∈ z70 D := by
  simpa only [div_eq_inv_mul] using pgMul hx (inv_pos.mpr hc)
theorem z282 {D x : z9} (hx : x ∈ z70 D) {l k : List H} {c : ℝ}
    (h : ∀ a, D (a :: l) ≤ c * D (a :: k)) : x l ≤ c * x k := by
  refine pgOn hx (P := fun z => z l ≤ c * z k)
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro z hz
  induction hz with
  | atom a => exact h a
  | add _ _ ha hb => rw [mul_add]; exact add_le_add ha hb
  | mul b hb _ ih => rw [mul_left_comm c]; exact mul_le_mul_of_nonneg_left ih hb.le
theorem pgPerm {n : ℕ} {D x : z9} (hD : z15 n D) (hx : x ∈ z70 D)
    {l k : List H} (p : l.Perm k) : x l = x k := by
  refine pgOn hx (P := fun z => z l = z k)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro z hz
  induction hz with
  | atom a => exact hD.perm (p.cons a)
  | add _ _ ha hb => exact congrArg₂ (· + ·) ha hb
  | mul b _ _ ih => exact congrArg (b * ·) ih
theorem z223 {l₁ l₂ : List H} {a : H} :
    (l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact List.Perm.refl _
  | cons x l ih =>
    exact (ih.cons x).trans (List.Perm.swap a x (l ++ l₂))
theorem z366 {n : ℕ} {D : z9} (hD : z15 n D)
    (l k : List H) (hl : l.length = k.length) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, D (a :: l) ≤ c * D (a :: k) := by
  suffices ∃ c : ℝ, 0 < c ∧ ∀ t : List H, D (l ++ t) ≤ c * D (k ++ t) by
    obtain ⟨c,hc,h⟩ := this
    exact ⟨c,hc,fun a => by
      change D ([a] ++ l) ≤ c * D ([a] ++ k)
      rw [hD.perm (List.perm_append_comm (l₁ := [a]) (l₂ := l)),
        hD.perm (List.perm_append_comm (l₁ := [a]) (l₂ := k))]
      exact h [a]⟩
  induction l generalizing k with
  | nil =>
    have : k = [] := by simpa using hl.symm
    exact ⟨1,one_pos,fun t => by simp [this]⟩
  | cons a l ih =>
    cases k with
    | nil => simp at hl
    | cons b k =>
      obtain ⟨c,hc,h⟩ := ih k (by simpa using hl)
      obtain ⟨d,hd,h'⟩ := hD.cmp a b
      refine ⟨d*c,mul_pos hd hc,fun t => ?_⟩
      simp only [List.cons_append,mul_assoc]
      apply (h' _).trans
      apply mul_le_mul_of_nonneg_left _ hd.le
      rw [hD.perm (z223 (a := b) (l₁ := l) (l₂ := t)).symm,
        hD.perm (z223 (a := b) (l₁ := k) (l₂ := t)).symm]
      exact h (b :: t)
theorem z602 {n : ℕ} {D x : z9} (hD : z15 (n+1) D)
    (hx : x ∈ z70 D) (l : List H) (hl : l.length ≠ n) : x l = 0 := by
  refine pgOn hx (P := fun z => z l = 0) (isClosed_eq (by fun_prop) continuous_const) ?_
  intro z hz
  induction hz with
  | atom a => exact hD.zero (a::l) (by simpa using hl)
  | add _ _ ha hb => simp only [ha,hb,add_zero]
  | mul b hb _ ih => simp only [ih,mul_zero]
theorem z99 {n : ℕ} {D x : z9} (hD : z15 (n+1) D)
    (hx : x ∈ z151 n D) : z15 n x := by
  refine ⟨hx.2,?_,z602 hD hx.1,fun p => pgPerm hD hx.1 p,?_⟩
  · intro l hl
    obtain ⟨c,hc,h⟩ := z366 hD (pgO n) l (by simp [pgO,hl])
    have hp := z282 hx.1 h
    rw [show x (pgO n) = 1 from hx.2] at hp
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hp) hc.le
  · intro a b
    obtain ⟨c,hc,h⟩ := hD.cmp a b
    refine ⟨c,hc,fun l => z282 hx.1 (fun g => ?_)⟩
    rw [hD.perm (List.Perm.swap a g l),hD.perm (List.Perm.swap b g l)]
    exact h (g::l)
theorem z609 {n : ℕ} {D : z9} (hD : z15 (n+1) D) :
    IsCompact (z151 n D) := by
  have hh (l : List H) : ∃ c : ℝ, ∀ x ∈ z151 n D, 0 ≤ x l ∧ x l ≤ c := by
    by_cases hl : l.length = n
    · obtain ⟨c,hc,h⟩ := z366 hD l (pgO n) (by simp [pgO,hl])
      refine ⟨c,fun x hx => ⟨((z99 hD hx).pos _ hl).le,?_⟩⟩
      simpa only [show x (pgO n) = 1 from hx.2, mul_one] using z282 hx.1 h
    · exact ⟨0,fun x hx => by rw [z602 hD hx.1 _ hl]; exact ⟨le_rfl,le_rfl⟩⟩
  choose c hc using hh
  refine (isCompact_Icc (a := (0 : z9)) (b := c)).of_isClosed_subset
    ((z218 _).inter (isClosed_eq (continuous_apply _) continuous_const)) ?_
  exact fun x hx => ⟨fun l => (hc l x hx).1,fun l => (hc l x hx).2⟩
def pgSc (D : z9) (g : H) (k : ℝ) : Prop :=
  ∀ l, pgT g D l = k * D l
theorem pgAct {n : ℕ} {D : z9} (hD : z15 (n+1) D)
    {g : H} {k : ℝ} (hk : 0 < k) (hg : pgSc D g k) :
    z180 (z151 n D) (pgO n) (pgT g) := by
  refine ⟨z609 hD,⟨z107 D 1,subset_closure (show z97 D _ from .atom 1),?_⟩,
    fun _ hx => hx.2,?_,?_,pgTc g,fun _ _ _ _ => rfl⟩
  · change D (1 :: pgO n) = 1
    simpa only [pgO,List.replicate_succ] using hD.norm
  · intro x hx y hy c hc
    rcases hc.eq_or_lt with rfl | hc
    · simpa using hx
    refine ⟨pgDiv (pgAdd hx.1 (pgMul hy.1 hc)) (by positivity : 0 < 1 + c),?_⟩
    change (x (pgO n) + c * y (pgO n)) / (1+c) = 1
    rw [show x (pgO n) = 1 from hx.2,show y (pgO n) = 1 from hy.2,mul_one,
      div_self (by positivity)]
  · intro x hx
    have hpos : 0 < pgT g x (pgO n) := (z99 hD hx).pos _ (by simp [pgO])
    refine ⟨hpos,pgDiv ?_ hpos,div_self hpos.ne'⟩
    refine pgOn hx.1 (P := fun z => pgT g z ∈ z70 D)
      ((z218 _).preimage (pgTc g)) ?_
    intro z hz
    induction hz with
    | atom a =>
      have e : pgT g (z107 D a) = fun l => k * z107 D (g⁻¹ * a) l := by
        funext l
        simpa only [z107, pgT,List.map_cons,mul_inv_cancel_left] using hg ((g⁻¹*a)::l)
      rw [e]
      exact pgMul (subset_closure (show z97 D _ from .atom _)) hk
    | add _ _ ha hb => exact pgAdd ha hb
    | mul _ hb _ ih => exact pgMul ih hb
def pgB (a : H) : z11 := Finsupp.single a 1
def z103 {b : ℕ} (Z : Fin b → z11) (l : List H) (i : Fin b) : z11 :=
  if h : i.val < l.reverse.length then pgB l.reverse[i.val] else Z i
def z80 {b : ℕ} (D : z53 b) (n : ℕ) (Z : Fin b → z11) : z9 :=
  fun l => if l.length = n then D (z103 Z l) else 0
def z112 {b : ℕ} (D : z53 b) : z9 := z80 D b 0
theorem z260 {b : ℕ} (Z : Fin b → z11) (l : List H)
    (i : Fin b) (hi : l.length ≤ i.val) (y : z11) :
    z103 (Function.update Z i y) l = Function.update (z103 Z l) i y := by
  funext j
  by_cases he : j = i
  · subst j
    simp [z103, hi.not_gt]
  · simp [z103, Function.update_of_ne he]
theorem z339 {b : ℕ} (Z : Fin b → z11) (l : List H) (a : H)
    (i : Fin b) (hi : l.length = i.val) :
    z103 Z (a::l) = Function.update (z103 Z l) i (pgB a) := by
  funext j
  by_cases he : j = i
  · subst j
    simp [z103,← hi]
  rw [Function.update_of_ne he]
  have hn : j.val ≠ i.val := fun h => he (Fin.ext h)
  by_cases hj : j.val < l.reverse.length
  · have hk : j.val < (a::l).reverse.length := by
      simp only [List.length_reverse,List.length_cons] at hj ⊢
      omega
    rw [z103,z103,dif_pos hk,dif_pos hj]
    simp only [List.reverse_cons, List.getElem_append_left hj]
  · have hk : ¬j.val < (a::l).reverse.length := by
      simp only [List.length_reverse,List.length_cons] at *
      omega
    rw [z103,z103,dif_neg hk,dif_neg hj]
theorem z378 {b : ℕ} (D : z53 b) (Z : Fin b → z11)
    (i : Fin b) (a : H) :
    z107 (z80 D (i.val+1) Z) a =
      z80 D i.val (Function.update Z i (pgB a)) := by
  funext l
  by_cases hl : l.length = i.val
  · simp only [z107,z80,List.length_cons,hl,↓reduceIte,
      z339 Z l a i hl,z260 Z l i hl.le]
  · simp [z107,z80,hl]
def pgLin {b : ℕ} (D : z53 b) (Z : Fin b → z11) (i : Fin b) :
    z11 →ₗ[ℝ] z9 where
  toFun y := z80 D i.val (Function.update Z i y)
  map_add' x y := by
    funext l
    by_cases hl : l.length = i.val
    · simp only [Pi.add_apply,z80,if_pos hl,z260 Z l i hl.le]
      exact D.map_update_add _ i _ _
    · simp [z80,hl]
  map_smul' c x := by
    funext l
    by_cases hl : l.length = i.val
    · simp only [RingHom.id_apply,Pi.smul_apply,z80,if_pos hl,z260 Z l i hl.le]
      exact D.map_update_smul _ i _ _
    · simp [z80,hl]
inductive z211 : z11 → Prop
  | atom (a : H) : z211 (pgB a)
  | add {x y} : z211 x → z211 y → z211 (x + y)
  | mul (c : ℝ) {x} : 0 < c → z211 x → z211 (c • x)
theorem z507 {x : z11} (hx : z211 x) (g : H) : 0 ≤ x g := by
  classical
  induction hx with
  | atom a => simp [pgB,Finsupp.single_apply]; split <;> norm_num
  | add _ _ ha hb => exact add_nonneg ha hb
  | mul c hc _ ih => exact mul_nonneg hc.le ih
theorem z665 {x : z11} (hx : z211 x) (f : z11 →ₗ[ℝ] ℝ)
    (h : ∀ g, 0 < f (pgB g)) : 0 < f x := by
  induction hx with
  | atom a => exact h a
  | add _ _ ha hb => rw [map_add]; exact add_pos ha hb
  | mul c hc _ ih => rw [map_smul]; exact mul_pos hc ih
theorem z298 {b : ℕ} (D : z53 b) (Z : Fin b → z11) (i : Fin b)
    {x : z9} (hx : z97 (z80 D (i.val+1) Z) x) :
    ∃ Y : z11, z211 Y ∧ x = pgLin D Z i Y := by
  induction hx with
  | atom a => exact ⟨pgB a,.atom a,z378 D Z i a⟩
  | add _ _ ha hb =>
    obtain ⟨A,hA,rfl⟩ := ha
    obtain ⟨B,hB,rfl⟩ := hb
    exact ⟨_,.add hA hB, (map_add (pgLin D Z i) A B).symm⟩
  | mul c hc _ ih =>
    obtain ⟨A,hA,rfl⟩ := ih
    exact ⟨_,.mul c hc hA,(map_smul (pgLin D Z i) c A).symm⟩
def pgQ {b : ℕ} (D : z53 b) (Z : Fin b → z11) (i j : Fin b)
    (h : i ≠ j) : z11 →ₗ[ℝ] z11 →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := z23 D i j Z x
    map_add' := fun y z => D.map_update_add _ _ _ _
    map_smul' := fun c y => D.map_update_smul _ _ _ _ }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change z23 D i j Z (x+y) z = z23 D i j Z x z + z23 D i j Z y z
    simp only [z23,Function.update_comm h]
    exact D.map_update_add _ i _ _
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change z23 D i j Z (c • x) z = c • z23 D i j Z x z
    simp only [z23,Function.update_comm h]
    exact D.map_update_smul _ i _ _
def z54 (n : ℕ) (F E : z9) : Prop :=
  ∀ p : List H, p.length + 1 = n → ∀ A B O : H, ∀ t : ℝ,
    let a := E (A::p)
    let r := t * E (B::p) + E (O::p)
    a^2 * (t^2 * F (B::B::p) + 2*t * F (B::O::p) + F (O::O::p)) +
      r^2 * F (A::A::p) ≤
      2*a*r * (t * F (A::B::p) + F (A::O::p))
structure z253 (n : ℕ) (F : z9) : Prop where
  pos : ∀ l, l.length = n → 0 < F l
  perm : ∀ {l k}, List.Perm l k → F l = F k
theorem z301 {n : ℕ} {F E : z9} (hF : z253 (n+1) F)
    (h : z97 F E) : z253 n E := by
  induction h with
  | atom a =>
    exact ⟨fun l hl => hF.pos (a::l) (by simp [hl]),fun p => hF.perm (p.cons a)⟩
  | add _ _ ha hb =>
    exact ⟨fun l hl => add_pos (ha.pos _ hl) (hb.pos _ hl),
      fun p => congrArg₂ (· + ·) (ha.perm p) (hb.perm p)⟩
  | mul c hc _ ih =>
    exact ⟨fun l hl => mul_pos hc (ih.pos _ hl),
      fun p => congrArg (c * ·) (ih.perm p)⟩
theorem z487 {b n : ℕ} {D : z53 b} (hD : z32 D)
    {Z : Fin b → z11} (hz : ∀ i g, 0 ≤ Z i g)
    (hn : n < b) (hf : z253 (n+1) (z80 D (n+1) Z))
    {E : z9} (he : z97 (z80 D (n+1) Z) E) :
    z54 n (z80 D (n+1) Z) E := by
  intro p hp A B O t
  let i : Fin b := ⟨n,hn⟩
  let j : Fin b := ⟨p.length,by omega⟩
  have hij : i ≠ j := by
    intro h
    have : n = p.length := congrArg Fin.val h
    omega
  let z := z103 Z p
  have hnn (k g) : 0 ≤ z k g := by
    unfold z z103
    split
    · exact z507 (.atom _) _
    · exact hz k g
  let Q := pgQ D z i j hij
  let F := z80 D (n+1) Z
  have ev (Y : z11) (x : H) :
      pgLin D Z i Y (x::p) = Q Y (pgB x) := by
    change z80 D i.val (Function.update Z i Y) (x::p) = _
    rw [z80,if_pos (by simpa only [List.length_cons] using hp),
      z339 _ p x j rfl,z260 _ _ i (by change p.length ≤ n; omega)]
    rfl
  have atF (x y : H) : Q (pgB x) (pgB y) = F (x::y::p) := by
    rw [← ev]
    change z80 D i.val (Function.update Z i (pgB x)) _ = _
    rw [← z378]
    rfl
  obtain ⟨Y,hY,ey⟩ := z298 D Z i he
  have atE (x : H) : Q Y (pgB x) = E (x::p) := by rw [← ev,ey]
  have hpos : 0 < Q Y Y := by
    apply z665 hY
    intro x
    rw [atE]
    exact (z301 hf he).pos _ (by simpa using hp)
  let a := E (A::p)
  let r := t * E (B::p) + E (O::p)
  let u : z11 := a • (t • pgB B + pgB O) - r • pgB A
  have hu : Q Y u = 0 := by
    simp only [u,map_sub,map_add,map_smul,smul_eq_mul,atE,a,r]
    ring
  have neg : Q u u ≤ 0 := hD.indexBound i j hij z hnn Y u hpos hu
  have sym (x y : H) : F (y::x::p) = F (x::y::p) := hf.perm (List.Perm.swap x y p)
  simp only [u,map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,atF] at neg
  rw [sym A B,sym A O,sym B O] at neg
  dsimp only [a,r,F] at neg ⊢
  linear_combination neg
def z116 {b : ℕ} (D : z53 b) (n : ℕ) : Set z9 :=
  {F | z253 n F ∧ ∃ Z : Fin b → z11, (∀ i g, 0 ≤ Z i g) ∧ F = z80 D n Z}
theorem z603 {b n : ℕ} {D : z53 b} (hD : z32 D)
    (hn : n < b) {F E : z9} (hf : F ∈ z116 D (n+1)) (he : z97 F E) :
    E ∈ z116 D n ∧ z54 n F E := by
  obtain ⟨h, Z, hz, rfl⟩ := hf
  let i : Fin b := ⟨n,hn⟩
  obtain ⟨Y,hY,ey⟩ := z298 D Z i he
  refine ⟨⟨z301 h he, Function.update Z i Y,?_,ey⟩,z487 hD hz hn h he⟩
  intro j g
  by_cases hj : j = i
  · subst j; rw [Function.update_self]; exact z507 hY g
  · rw [Function.update_of_ne hj]; exact hz j g
theorem z346 (n : ℕ) :
    IsClosed {p : z9 × z9 | z54 n p.1 p.2} := by
  simp only [z54,Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le (by fun_prop) (by fun_prop)
theorem z672 {F E : z9} (h : z97 F E) :
    ∃ f : z9 → z9, Continuous f ∧ f F = E ∧ ∀ x, z97 x (f x) := by
  induction h with
  | atom a =>
    exact ⟨fun x => z107 x a,by unfold z107; fun_prop,rfl,fun x => .atom _⟩
  | add _ _ ha hb =>
    obtain ⟨f,hf,rfl,hf'⟩ := ha
    obtain ⟨g,hg,rfl,hg'⟩ := hb
    exact ⟨fun x => f x + g x,hf.add hg,rfl,fun x => .add (hf' x) (hg' x)⟩
  | mul c hc _ ih =>
    obtain ⟨f,hf,rfl,hf'⟩ := ih
    exact ⟨fun x => c • f x,by fun_prop,rfl,fun x => .mul c hc (hf' x)⟩
theorem z204 {b n : ℕ} {D : z53 b} (hD : z32 D)
    (hn : n < b) {F E : z9} (hf : F ∈ closure (z116 D (n+1))) (he : E ∈ z70 F) :
    E ∈ closure (z116 D n) ∧ z54 n F E := by
  have cls : IsClosed {p : z9 × z9 | p.2 ∈ closure (z116 D n) ∧ z54 n p.1 p.2} :=
    (isClosed_closure.preimage continuous_snd).inter (z346 n)
  refine pgOn he (P := fun x => x ∈ closure (z116 D n) ∧ z54 n F x)
    (cls.preimage (show Continuous (fun x : z9 => (F,x)) by fun_prop)) ?_
  intro x hx
  obtain ⟨f,ct,rfl,hf'⟩ := z672 hx
  refine (closure_minimal ?_ (cls.preimage (continuous_id.prodMk ct))) hf
  intro y hy
  obtain ⟨h1,h2⟩ := z603 hD hn hy (hf' y)
  exact ⟨subset_closure h1,h2⟩
def z98 (F : z9) (A B : H) (c : ℝ) : Prop :=
  ∀ l, F (A::l) ≤ c * F (B::l)
theorem z277 {n : ℕ} {F : z9} (hf : z15 n F)
    {A B : H} {c : ℝ} (h : z98 F A B c) (p l : List H) :
    F (p ++ A::l) ≤ c * F (p ++ B::l) := by
  rw [hf.perm (z223 (a := A) (l₁ := p) (l₂ := l)),
    hf.perm (z223 (a := B) (l₁ := p) (l₂ := l))]
  exact h _
theorem z765 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) (p : List H) (hp : p.length+1=n)
    (A O : H) : E (A::p) * F (O::O::p) ≤ 2 * E (O::p) * F (A::O::p) := by
  have pos := he.pos (A::p) hp
  have hh := h p hp A A O 0
  have nn := mul_nonneg (sq_nonneg (E (O::p))) (hf.pos (A::A::p)
    (by simp only [List.length_cons]; omega)).le
  apply le_of_mul_le_mul_left _ pos
  dsimp only at hh
  linear_combination hh + nn
theorem pgNum {a d h J R S t c : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hh : 0 < h) (ht : 0 < t) (hj : 0 < J) (hc : a ≤ c * d)
    (ine : ∀ u : ℝ, u * a * S ≤ (u * d + h) * (u * J + R)) :
    S / d / (t+1) ≤ R / a / t + c * (J*h/a^2) := by
  have i := ine (t*h/d)
  have ii : t*a*S ≤ (t+1)*(t*h*J+R*d) := by
    apply le_of_mul_le_mul_left _ (div_pos hh hd)
    calc
      _ = t*h/d * a * S := by ring
      _ ≤ _ := i
      _ = _ := by field_simp
  field_simp
  linear_combination a * ii + (t * (t+1) * J * h) * hc
def pgR (F E : z9) (O : H) (l : List H) : ℝ := F (O::l) / E l
def pgU (F E : z9) (O A : H) (l : List H) : ℝ :=
  F (A::A::l) * E (O::l) / E (A::l)^2
theorem z379 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) (p : List H) (hp : p.length+1=n)
    (A B O : H) {c : ℝ} (h1 : z98 E A B c) (h2 : z98 F B A c)
    (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
    pgR F E O (B::p) / (t+1) ≤ pgR F E O (A::p) / t +
      c^2 * pgU F E O A p := by
  have eq (x y : H) : F (y::x::p) = F (x::y::p) := hf.perm (List.Perm.swap x y p)
  have ep (x : H) := he.pos (x::p) hp
  have fp (x y : H) := hf.pos (x::y::p) (by simp only [List.length_cons]; omega)
  unfold pgR pgU
  rw [eq B O,eq A O]
  apply le_trans (b := F (A::O::p) / E (A::p) / t +
    c * (F (A::B::p) * E (O::p) / E (A::p)^2))
  · apply pgNum (ep _) (ep _) (ep _) ht (fp _ _) (h1 _)
    intro u
    have H := h p hp A B O u
    dsimp only at H
    apply le_of_mul_le_mul_left _ (show 0 < 2 * E (A::p) from by have := ep A; positivity)
    have hn := mul_nonneg (sq_nonneg (E (A::p))) (add_nonneg
      (mul_nonneg (sq_nonneg u) (fp B B).le) (fp O O).le)
    have hn' := mul_nonneg (sq_nonneg (u * E (B::p) + E (O::p))) (fp A A).le
    linear_combination H + hn + hn'
  · apply add_le_add_right
    rw [sq c,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [← mul_div_assoc,← mul_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right ((eq B A).le.trans (h2 _)) (ep O).le
theorem pgUcmp {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) {A B O : H} {c : ℝ} (hc : 0 < c)
    (h1 : z98 E A B c) (h2 : z98 F B A c) (h3 : z98 E B A c)
    (l p : List H) (hp : l.length + p.length + 2 = n) :
    pgU F E O A (l ++ B::p) ≤ c^4 * pgU F E O A (l ++ A::p) := by
  have ep (x y : H) := he.pos (x::(l ++ y::p)) (by
    simp only [List.length_cons,List.length_append]
    omega)
  have fp (x : H) := hf.pos (A::A::(l ++ x::p)) (by
    simp only [List.length_cons,List.length_append]
    omega)
  have h₁ := z277 he h1 (A::l) p
  have h₂ := z277 hf h2 (A::A::l) p
  have h₃ := z277 he h3 (O::l) p
  simp only [List.cons_append] at h₁ h₂ h₃
  have h₄ := mul_le_mul (mul_le_mul h₂ h₃ (ep O B).le (mul_pos hc (fp A)).le)
    (pow_le_pow_left₀ (ep A A).le h₁ 2) (sq_nonneg _) (by
      have := fp A; have := ep O A; positivity)
  unfold pgU
  have e1 := ep A B
  have e2 := ep A A
  field_simp
  linear_combination h₄
def z217 (c : ℝ) : ℕ → ℝ
  | 0 => c^2
  | i+1 => c^2 + z217 c i * c^4
theorem z380 {c : ℝ} (hc : 0 < c) (i : ℕ) : 0 < z217 c i := by
  induction i with
  | zero => simp only [z217]; positivity
  | succ i ih => rw [z217]; positivity
theorem pgRep (A : H) (i : ℕ) (p : List H) :
    List.replicate i A ++ A::p = List.replicate (i+1) A ++ p := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [List.replicate_succ,List.cons_append] at *; rw [ih]
theorem pgStep {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) (A B O : H) {c : ℝ} (hc : 0 < c)
    (h1 : z98 E A B c) (h2 : z98 F B A c) (h3 : z98 E B A c)
    (i : ℕ) (p : List H) (hp : i+p.length+1=n) (t : ℝ) (ht : 0 < t) :
    pgR F E O (List.replicate (i+1) B ++ p) / (t + ↑(i+1 : ℕ)) ≤
    pgR F E O (List.replicate (i+1) A ++ p) / t +
      z217 c i * pgU F E O A (List.replicate i A ++ p) := by
  induction i generalizing p t with
  | zero =>
    simpa [z217] using z379 hf he h p (by omega) A B O h1 h2 hc t ht
  | succ i ih =>
    have hh := z379 hf he h (List.replicate (i+1) A ++ p)
      (by simp only [List.length_append,List.length_replicate]; omega) A B O h1 h2 hc t ht
    have hi := ih (B::p) (by simp only [List.length_cons]; omega) (t+1) (by positivity)
    have hu := pgUcmp (O := O) hf he hc h1 h2 h3 (List.replicate i A) p
      (by rw [List.length_replicate]; omega)
    have hm := mul_le_mul_of_nonneg_left hu (z380 hc i).le
    have eq : pgR F E O (B::(List.replicate (i+1) A ++ p)) =
        pgR F E O (List.replicate (i+1) A ++ B::p) := by
      have pp : List.Perm (List.replicate (i+1) A ++ B::p)
          (B::(List.replicate (i+1) A ++ p)) := z223
      rw [pgR,pgR,hf.perm (pp.cons O),he.perm pp]
    rw [eq] at hh
    rw [pgRep B] at hi
    rw [pgRep A] at hm
    rw [show A::(List.replicate (i+1) A ++ p) = List.replicate (i+2) A ++ p by
      rw [List.replicate_succ (n := i+1),List.cons_append]] at hh
    rw [show t+1+↑(i+1 : ℕ) = t+↑(i+1+1 : ℕ) by push_cast; ring] at hi
    rw [z217]
    linear_combination hi + hh + hm
abbrev PGP := ℕ → H → Prop
abbrev z179 := H → ℝ
def pgUp (P : PGP) (f : z179) (a : ℝ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k g, P k g → f g ≤ C * (1+k)^m * a^k
def pgLo (P : PGP) (f : z179) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k g, P k g → a^k ≤ C * f g
structure z81 (P : PGP) (f : z179) (a : ℝ) (m : ℕ) : Prop where
  pos : 0 < a
  lo : pgLo P f a
  up : pgUp P f a m
def z138 (P : PGP) (f : z179) (a : ℝ) : Prop :=
  0 < a ∧ pgLo P f a ∧ ∃ C : ℝ, 0 < C ∧ ∀ k g, P k g → f g ≤ C * a^k
theorem z195 {P f a} (h : z138 P f a) : z81 P f a 0 := by
  obtain ⟨ha,hl,C,hC,hf⟩ := h
  exact ⟨ha,hl,C,hC,fun k g hg => by simpa using hf k g hg⟩
theorem pgUni {P : PGP} (ne : ∀ k, ∃ g, P k g) {f : z179} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (lo : pgLo P f a) {m : ℕ} (up : pgUp P f b m) : a ≤ b := by
  obtain ⟨C,hC,hf⟩ := lo
  obtain ⟨D,hD,hd⟩ := up
  by_contra! h
  have hr : 1 < a/b := (one_lt_div hb).mpr h
  have ht := tendsto_pow_const_div_const_pow_of_one_lt m hr
  have hp : 0 < 1/(C*D*(2:ℝ)^m) := by positivity
  obtain ⟨k,hk,hle⟩ := ((Filter.eventually_ge_atTop 1).and (ht.eventually
    (gt_mem_nhds hp))).exists
  obtain ⟨g,hg⟩ := ne k
  have h1 := (hf k g hg).trans (mul_le_mul_of_nonneg_left (hd k g hg) hC.le)
  have h2 : 1 + (k:ℝ) ≤ 2 * k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 m) hD.le)
      (pow_nonneg hb.le k)) hC.le)
  rw [mul_pow] at h3
  change (k:ℝ)^m / (a/b)^k < 1/(C*D*(2:ℝ)^m) at hle
  rw [div_pow] at hle
  field_simp at hle
  linarith
theorem z347 {P : PGP} (ne : ∀ k, ∃ g, P k g) {f : z179} {a b : ℝ}
    {i j : ℕ} (ha : z81 P f a i) (hb : z81 P f b j) : a = b :=
  le_antisymm (pgUni ne ha.pos hb.pos ha.lo hb.up) (pgUni ne hb.pos ha.pos hb.lo ha.up)
theorem z334 {P : PGP} {f g : z179} {a b : ℝ}
    {i j : ℕ} (hf : z81 P f a i) (hg : z81 P g b j) (fp : ∀ x, 0 < f x) (gp : ∀ x, 0 < g x) :
    z81 P (fun x => f x * g x) (a*b) (i+j) := by
  refine ⟨mul_pos hf.pos hg.pos,?_,?_⟩
  · obtain ⟨C,hC,h⟩ := hf.lo
    obtain ⟨D,hD,h'⟩ := hg.lo
    refine ⟨C*D,mul_pos hC hD,fun k x hx => ?_⟩
    rw [mul_pow,mul_mul_mul_comm C]
    exact mul_le_mul (h k x hx) (h' k x hx) (pow_nonneg hg.pos.le _) (mul_pos hC (fp x)).le
  · obtain ⟨C,hC,h⟩ := hf.up
    obtain ⟨D,hD,h'⟩ := hg.up
    refine ⟨C*D,mul_pos hC hD,fun k x hx => ?_⟩
    rw [mul_pow,pow_add,mul_mul_mul_comm C,mul_mul_mul_comm]
    exact mul_le_mul (h k x hx) (h' k x hx) (gp x).le ((fp x).le.trans (h k x hx))
theorem z720 {P : PGP} {f g : z179} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {i : ℕ} (hf : pgUp P f a i) (hg : pgLo P g b)
    (gp : ∀ x, 0 < g x) : pgUp P (fun x => f x / g x) (a/b) i := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,h'⟩ := hg
  refine ⟨C*D,mul_pos hC hD,fun k x hx => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (h' k x hx)
    (show 0 ≤ C * (1+(k:ℝ))^i * a^k by positivity)
  have hp := gp x
  rw [div_pow]
  field_simp
  linear_combination hh + b^k * h k x hx
theorem z632 {P : PGP} {f : z179} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {i : ℕ} (hf : pgUp P f a i) : pgUp P f b i := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun k x hx => (h k x hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab _) (by positivity))⟩
theorem z734 {P : PGP} {f g : z179} {a C : ℝ} (ha : 1 ≤ a)
    (init : ∀ x, P 0 x → f x = 1) (b : ℕ) (hc : 0 < C)
    (step : ∀ k y, P (k+1) y → ∃ x, P k x ∧
      f y / (1+↑(k+1 : ℕ)*b) ≤ f x / (1+(k:ℝ)*b) + C * g x)
    {i : ℕ} (hg : pgUp P g a i) : pgUp P f a (i+2) := by
  obtain ⟨D,hD,h⟩ := hg
  have hh (N k : ℕ) (hk : k ≤ N) (y : H) (hy : P k y) :
      f y / (1+(k:ℝ)*b) ≤ 1 + k * (C * (D * (1+N)^i * a^N)) := by
    induction k generalizing y with
    | zero => simp [init y hy]
    | succ k ih =>
      obtain ⟨x,hx,hs⟩ := step k y hy
      have hkn : k ≤ N := by omega
      have hpn := pow_le_pow_right₀ ha hkn
      have hm : g x ≤ D * (1+N)^i * a^N := by
        apply (h k x hx).trans
        have ha0 : 0 < a := zero_lt_one.trans_le ha
        gcongr
      apply hs.trans
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact add_le_add (ih hkn x hx) (mul_le_mul_of_nonneg_left hm hc.le)
  refine ⟨(1+C*D)*(1+b),by positivity,fun k x hx => ?_⟩
  have hk := (div_le_iff₀ (by positivity : 0 < 1+(k:ℝ)*b)).mp (hh k k le_rfl x hx)
  have h1 : (1:ℝ) ≤ (1+k)^i * a^k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ ha)
  have h2 : (1:ℝ) + k * b ≤ (1+k)*(1+b) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) b]
  have ha0 := zero_lt_one.trans_le ha
  have h3 : 1 + k * (C * (D * (1+k)^i * a^k)) ≤
      (1+C*D)*(1+k)*((1+k)^i*a^k) := by
    have extra : 0 ≤ ((k:ℝ) + C*D) * ((1+(k:ℝ))^i*a^k) := by positivity
    linear_combination h1 + extra
  apply hk.trans
  apply (mul_le_mul h3 h2 (by positivity) (by positivity)).trans
  rw [pow_add]
  exact le_of_eq (by ring)
theorem z719 {P f a i j} (h : z81 P f a i) (hij : i ≤ j) :
    z81 P f a j := by
  obtain ⟨C,hC,hf⟩ := h.up
  refine ⟨h.pos,h.lo,C,hC,fun k x hx => (hf k x hx).trans ?_⟩
  have hp := h.pos
  gcongr
  simp
def z51 : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)*(z51 n + 2 + z51 n)
def pgV (F : z9) (n i : ℕ) (A : H) : ℝ :=
  F (List.replicate i A ++ pgO (n-i))
theorem z38 {n : ℕ} {F : z9} (hf : z15 n F) (i : ℕ) (hi : i ≤ n)
    (A : H) : 0 < pgV F n i A :=
  hf.pos _ (by simp only [pgO,List.length_append,List.length_replicate]; omega)
theorem z242 {n : ℕ} {F : z9} (hf : z15 n F) (x : H) :
    pgV F n 0 x = 1 := by simpa [pgV] using hf.norm
theorem z341 {n : ℕ} {F : z9} (hf : z15 n F) (i : ℕ) (hi : i ≤ n) :
    pgV F n i 1 = 1 := by
  unfold pgV pgO
  rw [← List.replicate_add,Nat.add_sub_of_le hi]
  exact hf.norm
theorem z239 (F : z9) (n : ℕ) (A : H) :
    pgV F n n A = pgT A F (pgO n) := by simp [pgV,pgT,pgO]
theorem z249 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) (A O : H) (i j : ℕ) (hij : i+j=n) :
    E (List.replicate i A ++ List.replicate j O) * F (List.replicate (n+1) O) ≤
    2^i * E (List.replicate n O) *
      F (List.replicate i A ++ List.replicate (j+1) O) := by
  induction i generalizing j with
  | zero =>
    have : j=n := by omega
    simp [this]
  | succ i ih =>
    let p := List.replicate i A ++ List.replicate j O
    have hp : p.length+1=n := by
      simp only [p,List.length_append,List.length_replicate]; omega
    have hi := ih (j+1) (by omega)
    have hh := z765 hf he h p hp A O
    have eq (j : ℕ) :
        (List.replicate i A ++ List.replicate (j+1) O).Perm
        (O::(List.replicate i A ++ List.replicate j O)) := by
      rw [List.replicate_succ (n := j)]
      exact z223
    have eq' : (List.replicate i A ++ List.replicate (j+2) O).Perm (O::O::p) :=
      (eq (j+1)).trans ((eq j).cons _)
    rw [he.perm (eq j),hf.perm eq'] at hi
    rw [List.replicate_succ (n := i),List.cons_append,List.cons_append,
      hf.perm ((eq j).cons A),pow_succ]
    have h0 := hf.pos (List.replicate (n+1) O) (by simp)
    have h1 := hf.pos (A::O::p) (by simp only [List.length_cons]; omega)
    have h2 := hf.pos (O::O::p) (by simp only [List.length_cons]; omega)
    apply le_of_mul_le_mul_left _ h2
    change F _ * (E (A::p) * _) ≤ _
    linear_combination F (List.replicate (n+1) O) * hh + 2 * F (A::O::p) * hi
theorem z620 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) (i : ℕ) (hi : i ≤ n) (x : H) :
    pgV E n i x ≤ 2^i * pgV F (n+1) i x := by
  have h1 := z249 hf he h x 1 i (n-i) (by omega)
  have hn : n+1-i=n-i+1 := by omega
  unfold pgV pgO
  rw [hn]
  simpa only [show List.replicate (n+1) (1:H) = pgO (n+1) from rfl,
    show List.replicate n (1:H) = pgO n from rfl,hf.norm,he.norm,mul_one] using h1
theorem z605 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) (i : ℕ) (hi : i ≤ n) (x : H) :
    pgV E n i x * pgV F (n+1) (n+1) x ≤
    2^(n-i) * pgV E n n x * pgV F (n+1) (i+1) x := by
  have h1 := z249 hf he h 1 x (n-i) i (by omega)
  rw [he.perm List.perm_append_comm,hf.perm (List.perm_append_comm
    (l₁ := List.replicate (n-i) (1:H)) (l₂ := List.replicate (i+1) x))] at h1
  simpa [pgV,pgO] using h1
theorem pgConc {b n : ℕ} {D : z53 b} (hD : z32 D) (hn : n < b)
    {F : z9} (hf : z15 (n+1) F) (hr : F ∈ closure (z116 D (n+1)))
    (i : ℕ) (hi : i < n) (x : H) :
    pgV F (n+1) (i+2) x * pgV F (n+1) i x ≤ 2 * pgV F (n+1) (i+1) x *
      pgV F (n+1) (i+1) x := by
  let p := List.replicate i x ++ pgO (n-1-i)
  have hp : p.length+1=n := by
    simp only [p,pgO,List.length_append,List.length_replicate]; omega
  have hs := (z204 hD hn hr
    (E := z107 F x) (subset_closure (show z97 F _ from .atom x))).2
  have h₂ := hf.pos (x::x::p) (by simp only [List.length_cons]; omega)
  have hh := hs p hp x x 1 0
  dsimp only [z107] at hh
  have eq (j : ℕ) :
      (List.replicate i x ++ pgO (j+1)).Perm (1::(List.replicate i x ++ pgO j)) := by
    rw [pgO,List.replicate_succ]
    exact z223
  have v₁ : pgV F (n+1) i x = F (1::1::p) := by
    rw [pgV,show n+1-i=n-1-i+2 by omega]
    exact hf.perm ((eq _).trans ((eq _).cons _))
  have v₂ : pgV F (n+1) (i+1) x = F (x::1::p) := by
    rw [pgV,show n+1-(i+1)=n-1-i+1 by omega,List.replicate_succ,List.cons_append]
    exact hf.perm ((eq _).cons _)
  have v₃ : pgV F (n+1) (i+2) x = F (x::x::p) := by
    rw [pgV,show n+1-(i+2)=n-1-i by omega,List.replicate_succ,List.replicate_succ (n := i)]
    rfl
  rw [v₁,v₂,v₃]
  apply le_of_mul_le_mul_left _ h₂
  have nn := mul_nonneg (sq_nonneg (F (x::1::p))) h₂.le
  linear_combination hh + nn
def z292 (P : PGP) (F E : z9) : Prop :=
  (∀ g, P 0 g → g = 1) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ k y, P (k+1) y → ∃ x, P k x ∧
    z98 E x y c ∧ z98 F y x c ∧ z98 E y x c
theorem z604 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) {P : PGP} (hs : z292 P F E)
    (i : ℕ) (hi : i < n) (r : ℝ) (hr : 1 ≤ r)
    {m : ℕ} (hu : pgUp P (fun x => pgV F (n+1) (i+2) x * pgV E n i x /
      (pgV E n (i+1) x)^2) r m) :
    pgUp P (fun x => pgV F (n+1) (i+1) x / pgV E n (i+1) x) r (m+2) := by
  obtain ⟨h0,c,hc,hc'⟩ := hs
  refine z734 hr ?_ (i+1) (z380 hc i) ?_ hu
  · intro x hx
    rw [h0 x hx,z341 hf _ (by omega),z341 he _ (by omega),div_one]
  intro k y hy
  obtain ⟨x,hx,h1,h2,h3⟩ := hc' k y hy
  refine ⟨x,hx,?_⟩
  let j := n-(i+1)
  have hp : i+(pgO j).length+1=n := by simp only [pgO,List.length_replicate,j]; omega
  have hh := pgStep hf he h x y 1 hc h1 h2 h3 i (pgO j) hp (1+(k:ℝ)*↑(i+1 : ℕ))
    (by positivity)
  have eq (m : ℕ) (z : H) :
      (List.replicate m z ++ pgO (j+1)).Perm (1::(List.replicate m z ++ pgO j)) := by
    rw [pgO,List.replicate_succ]
    exact z223
  have v (z : H) : pgV F (n+1) (i+1) z / pgV E n (i+1) z =
      pgR F E 1 (List.replicate (i+1) z ++ pgO j) := by
    rw [pgV,show n+1-(i+1)=j+1 by dsimp [j]; omega,hf.perm (eq _ _)]
    rfl
  rw [v y,v x,show 1+↑(k+1 : ℕ)*↑(i+1 : ℕ) =
    1+(k:ℝ)*↑(i+1 : ℕ)+↑(i+1 : ℕ) by push_cast; ring]
  rw [pgV,pgV,pgV,show n+1-(i+2)=j by dsimp [j]; omega,
    show n-i=j+1 by dsimp [j]; omega,he.perm (eq _ _)]
  simpa only [pgU, List.replicate_succ,List.cons_append,j] using hh
theorem z589 {P : PGP} {f g : z179} {a b : ℝ} (ha : 0 < a)
    (_hb : 0 < b) {i j : ℕ} (hf : pgUp P (fun x => f x / g x) a i)
    (hg : pgUp P g b j) (gp : ∀ x, 0 < g x) :
    pgUp P f (a*b) (i+j) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,h'⟩ := hg
  refine ⟨C*D,mul_pos hC hD,fun k x hx => ?_⟩
  have h1 := (div_le_iff₀ (gp x)).mp (h k x hx)
  apply h1.trans
  rw [pow_add,mul_pow,mul_mul_mul_comm C,mul_mul_mul_comm (C * _)]
  exact mul_le_mul_of_nonneg_left (h' k x hx) (by positivity)
def z45 (n : ℕ) (d : ℝ) (e : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i = n+1 then d * e n else max (e i) (d * e (i-1))
theorem z165 {i n : ℕ} (hi : i < n) (d : ℝ) (e : ℕ → ℝ) :
    z45 n d e (i+1) = max (e (i+1)) (d * e i) := by simp [z45,hi.ne]
theorem z583 {i n : ℕ} (hi : i < n) (d : ℝ) (e : ℕ → ℝ)
    (hp : ∀ i, i ≤ n → 0 < e i)
    (hc : ∀ i, i+2 ≤ n → e (i+2)*e i ≤ e (i+1)*e (i+1)) :
    z45 n d e (i+2) * e i ≤ z45 n d e (i+1) * e (i+1) := by
  rw [z165 hi]
  have hh : d * e (i+1) * e i ≤ max (e (i+1)) (d*e i) * e (i+1) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _ hi).le
  rcases Nat.eq_or_lt_of_le hi with he | he
  · rw [show z45 n d e (i+2) = d * e (i+1) by subst n; simp [z45]]
    exact hh
  rw [z165 he,max_mul_of_nonneg _ _ (hp i hi.le).le]
  exact max_le ((hc i he).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp _ hi).le)) hh
theorem z740 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) {P : PGP} {d : ℝ} {e : ℕ → ℝ}
    (hd : 0 < d) (hen : z138 P (pgV E n n) (e n))
    (hfn : z138 P (pgV F (n+1) (n+1)) (d*e n))
    (hl : ∀ i, i ≤ n → pgLo P (pgV E n i) (e i))
    (i : ℕ) (hi : i < n) : pgLo P (pgV F (n+1) (i+1)) (z45 n d e (i+1)) := by
  rw [z165 hi]
  rcases le_total (d * e i) (e (i+1)) with ht | ht
  · rw [max_eq_left ht]
    obtain ⟨C,hC,hh⟩ := hl (i+1) hi
    refine ⟨C*2^(i+1),by positivity,fun k x hx => ?_⟩
    rw [mul_assoc]
    exact (hh k x hx).trans (mul_le_mul_of_nonneg_left (z620 hf he h _ hi x) hC.le)
  rw [max_eq_right ht]
  obtain ⟨C,hC,hh⟩ := hl i hi.le
  obtain ⟨D,hD,hh'⟩ := hfn.2.1
  obtain ⟨K,hK,hk⟩ := hen.2.2
  have hn := hen.1
  refine ⟨C*D*2^(n-i)*K,by positivity,fun k x hx => ?_⟩
  have h1 := mul_le_mul (hh k x hx) (hh' k x hx) (by positivity)
    (mul_pos hC (z38 he i hi.le x)).le
  have h2 := z605 hf he h i hi.le x
  have h3 := hk k x hx
  rw [mul_pow] at h1 ⊢
  apply le_of_mul_le_mul_right _ (pow_pos hn k)
  have hv := z38 hf (i+1) (by omega) x
  linear_combination h1 + C*D*h2 + C*D*2^(n-i)*pgV F (n+1) (i+1) x * h3
theorem z730 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) {P : PGP} (hs : z292 P F E)
    {d : ℝ} {e : ℕ → ℝ}
    (er : ∀ i, i ≤ n → z81 P (pgV E n i) (e i) (z51 n))
    (ec : ∀ i, i+2 ≤ n → e (i+2)*e i ≤ e (i+1)*e (i+1))
    (i : ℕ) (hi : i < n) {m : ℕ} (ih : z81 P (pgV F (n+1) (i+2)) (z45 n d e (i+2)) m) :
    pgUp P (pgV F (n+1) (i+1)) (z45 n d e (i+1)) (m+z51 n+2+z51 n) := by
  have h1 := er (i+1) hi
  have h0 := er i hi.le
  have hi2 : i+2 ≤ n+1 := by omega
  have hm : 1 ≤ z45 n d e (i+1) / e (i+1) := by
    rw [z165 hi]
    exact (one_le_div h1.pos).mpr (le_max_left _ _)
  have hu := z334 ih h0 (z38 hf _ hi2) (z38 he _ hi.le)
  have hv := z334 h1 h1 (z38 he _ hi) (z38 he _ hi)
  have hw := z720 hu.pos hv.pos hu.up hv.lo
    (fun x => mul_pos (z38 he _ hi x) (z38 he _ hi x))
  have heq : z45 n d e (i+2) * e i / (e (i+1)*e (i+1)) ≤
      z45 n d e (i+1) / e (i+1) := by
    rw [show z45 n d e (i+2) * e i / (e (i+1)*e (i+1)) =
      z45 n d e (i+2) * e i / e (i+1) / e (i+1) by ring, div_le_div_iff_of_pos_right h1.pos]
    exact (div_le_iff₀ h1.pos).mpr (z583 hi _ _ (fun j hj => (er j hj).pos) ec)
  have hg := z632 (div_pos hu.pos hv.pos) heq hw
  have hr := z604 hf he h hs i hi _ hm (by simpa only [sq] using hg)
  simpa only [div_mul_cancel₀ _ h1.pos.ne'] using
    z589 (zero_lt_one.trans_le hm) h1.pos hr h1.up (z38 he _ hi)
theorem pgAsc {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) (h : z54 n F E) {P : PGP} (hs : z292 P F E)
    {d : ℝ} {e : ℕ → ℝ} (hd : 0 < d)
    (hen : z138 P (pgV E n n) (e n))
    (hfn : z138 P (pgV F (n+1) (n+1)) (d*e n))
    (er : ∀ i, i ≤ n → z81 P (pgV E n i) (e i) (z51 n))
    (ec : ∀ i, i+2 ≤ n → e (i+2)*e i ≤ e (i+1)*e (i+1)) :
    ∀ i, i ≤ n+1 → z81 P (pgV F (n+1) i) (z45 n d e i) (z51 (n+1)) := by
  intro i hi
  let q := z51 n+2+z51 n
  have hq : (n+1-i)*q ≤ z51 (n+1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine z719 ?_ hq
  clear hq
  generalize hk : n+1-i = k
  induction k generalizing i with
  | zero =>
    have htop : i = n+1 := by omega
    subst i
    simpa [z45] using z195 hfn
  | succ k ih =>
    cases i with
    | zero =>
      rw [show z45 n d e 0 = 1 by simp [z45]]
      refine ⟨one_pos,⟨1,one_pos,?_⟩,1,one_pos,?_⟩
      · intro j x hx
        simp [z242 hf]
      · intro j x hx
        simp only [z242 hf,one_pow,one_mul,mul_one]
        exact one_le_pow₀ (by simp)
    | succ i =>
      have hi' : i < n := by omega
      have nextRate := ih (i+2) (by omega) (by omega)
      rw [Nat.succ_mul,show k*q+q = k*q+z51 n+2+z51 n by unfold q; omega]
      refine ⟨?_,z740 hf he h hd hen hfn (fun j hj => (er j hj).lo) _ hi',
        z730 hf he h hs er ec i hi' nextRate⟩
      rw [z165 hi']
      exact (er _ hi').pos.trans_le (le_max_left _ _)
def z58 (n : ℕ) (F : z9) (K : Subgroup H) :=
  ∀ g ∈ K, pgSc F g (pgV F n n g)
theorem z454 {n : ℕ} {F : z9} {K : Subgroup H} :
    z58 n F K ↔ ∀ g ∈ K, F ∈ z197 (pgO n) g := by
  simp only [z58,pgSc,z239,z197,Set.mem_ofPred_eq]
theorem z579 {n : ℕ} {F : z9} {K : Subgroup H} (h : z58 n F K)
    {g : H} (hg : g ∈ K) (x : H) :
    pgV F n n (g*x) = pgV F n n g * pgV F n n x := by
  rw [z239,z205,z239 F n x]
  exact h g hg _
theorem pgPowV {n : ℕ} {F : z9} (hf : z15 n F) {K : Subgroup H}
    (h : z58 n F K) {g : H} (hg : g ∈ K) (k : ℕ) :
    pgV F n n (g^k) = (pgV F n n g)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,z341 hf _ le_rfl]
  | succ k ih => rw [pow_succ',pow_succ' (pgV _ _ _ _),z579 h hg,ih]
theorem z190 {n : ℕ} {F : z9} (hf : z15 n F)
    {A B : H} {c d : ℝ} (hc : c ≤ d) (h : z98 F A B c) : z98 F A B d := by
  intro l
  apply (h l).trans
  apply mul_le_mul_of_nonneg_right hc
  by_cases hl : (B::l).length = n
  · exact (hf.pos _ hl).le
  · rw [hf.zero _ hl]
theorem z233 {n : ℕ} {F : z9} (hf : z15 n F) {K : Subgroup H}
    (ha : z58 n F K) {g : H} (hg : g ∈ K) {x y : H} {c : ℝ}
    (h : z98 F x y c) : z98 F (g*x) (g*y) c := by
  intro l
  let p := l.map (g⁻¹ * ·)
  have e (a : H) : F ((g*a)::l) = pgV F n n g * F (a::p) := by
    simpa [pgT,p,List.map_map,Function.comp_def] using ha g hg (a::p)
  rw [e,e,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h p) (z38 hf n le_rfl g).le
def z244 (P : PGP) (K : Subgroup H) : Prop :=
  (∀ g, P 0 g → g = 1) ∧ (∀ k g, P k g → g ∈ K) ∧
  ∃ s : Finset H, ∀ k y, P (k+1) y → ∃ x, P k x ∧ ∃ a ∈ s, y = x*a
theorem z305 {n : ℕ} {F E : z9} (hf : z15 (n+1) F)
    (he : z15 n E) {K : Subgroup H} (ha : z58 (n+1) F K) (hb : z58 n E K)
    {P : PGP} (hp : z244 P K) : z292 P F E := by
  obtain ⟨h0,hk,s,hs⟩ := hp
  have good (a : H) : ∃ c : ℝ, 0 < c ∧ z98 E 1 a c ∧ z98 F a 1 c ∧ z98 E a 1 c := by
    obtain ⟨u,hu,hu'⟩ := he.cmp 1 a
    obtain ⟨v,hv,hv'⟩ := hf.cmp a 1
    obtain ⟨w,hw,hw'⟩ := he.cmp a 1
    exact ⟨u+v+w, by positivity, z190 he (by linarith) hu',
      z190 hf (by linarith) hv',z190 he (by linarith) hw'⟩
  choose c hc hc' using good
  let C := 1 + ∑ a ∈ s, c a
  have hn (a) (_ : a ∈ s) : 0 ≤ c a := (hc a).le
  have hs0 := Finset.sum_nonneg hn
  refine ⟨h0,C,by unfold C; positivity,?_⟩
  intro k y hy
  obtain ⟨x,hx,a,has,rfl⟩ := hs k y hy
  have hl : c a ≤ C := (Finset.single_le_sum hn has).trans (by unfold C; linarith)
  obtain ⟨h1,h2,h3⟩ := hc' a
  have hm := hk k x hx
  refine ⟨x,hx,?_,?_,?_⟩
  · simpa only [mul_one] using z233 he hb hm (z190 he hl h1)
  · simpa only [mul_one] using z233 hf ha hm (z190 hf hl h2)
  · simpa only [mul_one] using z233 he hb hm (z190 he hl h3)
def z248 (M : Subgroup H) := ∀ a ∈ M, ∀ b ∈ M, a*b=b*a
theorem z376 {n : ℕ} {F : z9} (hf : z15 (n+1) F)
    (M : Subgroup H) (ha : z58 (n+1) F M) (hm : z248 M) :
    ∃ E ∈ z151 n F, z58 n E M := by
  have ht (g) (hg : g ∈ M) := pgAct hf (z38 hf _ le_rfl _) (ha g hg)
  obtain ⟨E,hE,he⟩ := z458 M ht (by
    intro a h₁ b h₂
    refine ⟨1,fun x _ l => ?_⟩
    rw [one_mul,← z205,← z205,hm a h₁ b h₂])
  exact ⟨E,hE,z454.mpr he⟩
def z102 (g : H) : PGP := fun k x => x = g^k
theorem z582 {K : Subgroup H} {g : H} (h : g ∈ K) :
    z244 (z102 g) K := by
  classical
  exact ⟨fun x hx => hx.trans (pow_zero _),fun k x hx => hx.symm ▸ K.pow_mem h k,
    {g},fun k y hy => ⟨g^k,rfl,g,Finset.mem_singleton_self _,hy.trans (pow_succ _ _)⟩⟩
theorem z285 {n : ℕ} {F : z9} (hf : z15 n F) {M : Subgroup H}
    (ha : z58 n F M) {g : H} (hg : g ∈ M) :
    z138 (z102 g) (pgV F n n) (pgV F n n g) := by
  refine ⟨z38 hf _ le_rfl _,⟨1,one_pos,?_⟩,1,one_pos,?_⟩ <;>
    intro k x hx <;> change x = g^k at hx <;> rw [hx,pgPowV hf ha hg,one_mul]
theorem z649 {b n : ℕ} {D : z53 b} (hD : z32 D)
    (hn : n ≤ b) {F : z9} (hf : z15 n F) (hr : F ∈ closure (z116 D n))
    {g : H} {e : ℕ → ℝ}
    (er : ∀ i, i ≤ n → z81 (z102 g) (pgV F n i) (e i) (z51 n)) :
    ∀ i, i+2 ≤ n → e (i+2)*e i ≤ e (i+1)*e (i+1) := by
  intro i hi
  cases n with
  | zero => omega
  | succ n =>
    have h1 := z334 (er _ hi) (er i (by omega)) (z38 hf _ hi) (z38 hf _ (by omega))
    have he := er (i+1) (by omega)
    have h2 := z334 he he (z38 hf _ (by omega)) (z38 hf _ (by omega))
    obtain ⟨C,hC,H⟩ := h2.up
    apply pgUni (P := z102 g) (fun k => ⟨g^k,rfl⟩) h1.pos h2.pos h1.lo (m := z51 (n+1)+z51 (n+1))
    refine ⟨2*C,by positivity,fun k x hx => ?_⟩
    apply (pgConc hD hn hf hr i (by omega) x).trans
    simp only [mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (H k x hx) (by norm_num : (0:ℝ) ≤ 2)
theorem z505 {b n : ℕ} {D : z53 b} (hD : z32 D)
    (hn : n < b) {F E : z9} (hf : z15 (n+1) F)
    (hr : F ∈ closure (z116 D (n+1))) (he : E ∈ z151 n F)
    {M : Subgroup H} (ha : z58 (n+1) F M) (hb : z58 n E M)
    {g : H} (hg : g ∈ M) {e : ℕ → ℝ}
    (er : ∀ i, i ≤ n → z81 (z102 g) (pgV E n i) (e i) (z51 n)) :
    ∀ i, i ≤ n+1 → z81 (z102 g) (pgV F (n+1) i)
      (z45 n (pgV F (n+1) (n+1) g / pgV E n n g) e i) (z51 (n+1)) := by
  have hE := z99 hf he
  obtain ⟨hr',h⟩ := z204 hD hn hr he.1
  have hen := z285 hE hb hg
  have eq := z347 (P := z102 g) (fun k => ⟨g^k,rfl⟩) (er n le_rfl) (z195 hen)
  have hp := z38 hE n le_rfl g
  apply pgAsc hf hE h (z305 hf hE ha hb (z582 hg))
    (div_pos (z38 hf _ le_rfl _) hp) _ _ er (z649 hD hn.le hE hr' er)
  · rwa [eq]
  · rw [eq,div_mul_cancel₀ _ hp.ne']
    exact z285 hf ha hg
theorem z442 {b : ℕ} {D : z53 b} (hD : z32 D)
    {M : Subgroup H} (hm : z248 M) {g : H} (hg : g ∈ M)
    (n : ℕ) (hn : n ≤ b) (F : z9) (hf : z15 n F)
    (hr : F ∈ closure (z116 D n)) (ha : z58 n F M) :
    ∃ e : ℕ → ℝ, ∀ i, i ≤ n → z81 (z102 g) (pgV F n i) (e i) (z51 n) := by
  induction n generalizing F with
  | zero =>
    refine ⟨fun _ => pgV F 0 0 g,fun i hi => ?_⟩
    have : i = 0 := by omega
    subst i
    exact z195 (z285 hf ha hg)
  | succ n ih =>
    obtain ⟨E,he,hb⟩ := z376 hf M ha hm
    obtain ⟨e,er⟩ := ih (by omega) E (z99 hf he) (z204 hD hn hr he.1).1 hb
    exact ⟨_,z505 hD hn hf hr he ha hb hg er⟩
def pgLog {n : ℕ} {F : z9} (hf : z15 n F) {M : Subgroup H}
    (ha : z58 n F M) : Additive M →+ ℝ where
  toFun x := Real.log (pgV F n n x.toMul.val)
  map_zero' := by
    change Real.log (pgV F n n 1) = 0
    rw [z341 hf n le_rfl,Real.log_one]
  map_add' x y := by
    change Real.log (pgV F n n (x.toMul.val*y.toMul.val)) = _
    rw [z579 ha x.toMul.property,Real.log_mul
      (z38 hf _ le_rfl _).ne' (z38 hf _ le_rfl _).ne']
theorem z606 (n : ℕ) (d : ℝ) (e : ℕ → ℝ) (he : e 0 = 1)
    (hp : ∀ i, i ≤ n → 0 < e i) :
    ∃ i : Fin (n+1), z45 n d e (i.val+1) / z45 n d e i.val = d := by
  have hh : ∃ i : ℕ, i ≤ n ∧ z45 n d e (i+1) = d * e i :=
    ⟨n,le_rfl,by simp [z45]⟩
  classical
  let i := Nat.find hh
  obtain ⟨hi,eq⟩ := Nat.find_spec hh
  change i ≤ n at hi
  change z45 n d e (i+1) = d * e i at eq
  have h0 : z45 n d e i = e i := by
    by_cases h : i = 0
    · simp [h,z45,he]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h
    have ht : j < n := by omega
    have hn := Nat.find_min hh (show j < i by omega)
    rw [hj,z165 ht]
    apply max_eq_left
    by_contra! hx
    exact hn ⟨ht.le,by rw [z165 ht,max_eq_right hx.le]⟩
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,?_⟩
  change z45 n d e (i+1) / z45 n d e i = d
  rw [eq,h0,mul_div_cancel_right₀ _ (hp _ hi).ne']
theorem z731 {M : Subgroup H} (s : Finset (Additive M →+ ℝ)) :
    ∃ x : Additive M, ∀ f ∈ s, f ≠ 0 → f x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert f s _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases hf : f = 0
    · refine ⟨x,fun g hg hg' => hx g ?_ hg'⟩
      exact (Finset.mem_insert.mp hg).resolve_left (by exact fun h => hg' (h.trans hf))
    have hy : ∃ y, f y ≠ 0 := by
      by_contra! h
      exact hf (AddMonoidHom.ext fun y => h y)
    obtain ⟨y,hy⟩ := hy
    let bad (g : Additive M →+ ℝ) := {k : ℕ | g ≠ 0 ∧ g (x + k • y) = 0}
    have fin (g) (hg : g ∈ insert f s) : (bad g).Finite := by
      apply Set.Subsingleton.finite
      intro a ha b hb
      obtain ⟨hg0,ea⟩ := ha
      have eb := hb.2
      simp only [map_add,map_nsmul,nsmul_eq_mul] at ea eb
      have gn : g y ≠ 0 := by
        intro eq
        rcases Finset.mem_insert.mp hg with rfl|hh
        · exact hy eq
        · exact hx g hh hg0 (by simpa [eq] using ea)
      have eq : (a:ℝ) = b := mul_right_cancel₀ gn (by linarith)
      exact_mod_cast eq
    have u := (Finset.finite_toSet (insert f s)).biUnion fin
    obtain ⟨k,hk⟩ := u.exists_notMem
    exact ⟨x + k • y,fun g hg hg0 hh => hk (Set.mem_iUnion₂.mpr ⟨g,hg,hg0,hh⟩)⟩
theorem z384 {M : Subgroup H} (S : Set (Additive M →+ ℝ)) (n : ℕ)
    (hs : ∀ x : Additive M, ∃ f : Fin n → ℝ, ∀ χ ∈ S, ∃ i, χ x = f i) :
    S.Finite := by
  classical
  by_contra hn
  obtain ⟨s,hsub,hcard⟩ := Set.Infinite.exists_subset_card_eq hn (n+1)
  obtain ⟨x,hx⟩ := z731 ((s ×ˢ s).image fun p => p.1 - p.2)
  obtain ⟨f,hf⟩ := hs x
  have inj : Set.InjOn (fun χ : Additive M →+ ℝ => χ x) ↑s := by
    intro χ hχ ψ hψ h
    by_contra hne
    apply hx (χ-ψ) (Finset.mem_image.mpr
      ⟨(χ,ψ),Finset.mem_product.mpr ⟨hχ,hψ⟩,rfl⟩) (sub_ne_zero.mpr hne)
    exact sub_eq_zero.mpr h
  have le : s.card ≤ (Finset.univ.image f).card := by
    apply Finset.card_le_card_of_injOn (fun χ : Additive M →+ ℝ => χ x) _ inj
    intro χ hχ
    obtain ⟨i,hi⟩ := hf χ (hsub hχ)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩
  have h := le.trans Finset.card_image_le
  simp [hcard] at h
def z200 (M : Subgroup H) (n : ℕ) (F : z9) (hf : z15 (n+1) F) :=
  {χ : Additive M →+ ℝ | ∃ E : z9, ∃ h : E ∈ z151 n F,
    ∃ ha : z58 n E M, χ = pgLog (z99 hf h) ha}
theorem z431 {b n : ℕ} {D : z53 b} (hD : z32 D)
    (hn : n < b) {F : z9} (hf : z15 (n+1) F)
    (hr : F ∈ closure (z116 D (n+1))) {M : Subgroup H}
    (hm : z248 M) (ha : z58 (n+1) F M) : (z200 M n F hf).Finite := by
  apply z384 _ (n+1)
  intro x
  let g := x.toMul.val
  have hg : g ∈ M := x.toMul.property
  obtain ⟨f,hf'⟩ := z442 hD hm hg _ hn F hf hr ha
  refine ⟨fun i => Real.log (pgV F (n+1) (n+1) g) - Real.log (f (i.val+1) / f i.val),?_⟩
  rintro χ ⟨E,hE,hb,rfl⟩
  have he := z99 hf hE
  obtain ⟨e,er⟩ := z442 hD hm hg _ hn.le E he (z204 hD hn hr hE.1).1 hb
  let d := pgV F (n+1) (n+1) g / pgV E n n g
  have ue (i) (hi : i ≤ n+1) : f i = z45 n d e i :=
    z347 (P := z102 g) (fun k => ⟨g^k,rfl⟩) (hf' _ hi) (z505 hD hn hf hr hE ha hb hg er i hi)
  have e0 : e 0 = 1 := by
    have ht : z81 (z102 g) (pgV E n 0) 1 0 :=
      ⟨one_pos,⟨1,one_pos,fun _ z _ => by simp [z242 he]⟩,1,one_pos,
        fun _ z _ => by simp [z242 he]⟩
    exact z347 (P := z102 g) (fun k => ⟨g^k,rfl⟩) (er _ (Nat.zero_le _)) ht
  obtain ⟨i,hi⟩ := z606 n d e e0 (fun j hj => (er j hj).pos)
  refine ⟨i,?_⟩
  change Real.log (pgV E n n g) = Real.log (pgV F (n+1) (n+1) g) - Real.log (f (i.val+1) / f i.val)
  rw [ue (i.val+1) i.isLt,ue i.val i.isLt.le,hi]
  unfold d
  rw [Real.log_div
    (z38 hf _ le_rfl _).ne' (z38 he _ le_rfl _).ne']
  ring
def z590 (K M : Subgroup H) [hm : M.Normal] (v : H → ℝ) : Subgroup H where
  carrier := {g | g ∈ K ∧ ∀ a ∈ M, v (g*a*g⁻¹) = v a}
  one_mem' := ⟨K.one_mem,by simp⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    refine ⟨K.mul_mem hg hh,fun a ha => ?_⟩
    rw [show g*h*a*(g*h)⁻¹ = g*(h*a*h⁻¹)*g⁻¹ by group,
      hg' _ (hm.conj_mem _ ha _),hh' _ ha]
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    refine ⟨K.inv_mem hg,fun a ha => ?_⟩
    simpa [mul_assoc] using (hg' _ (hm.conj_mem _ ha g⁻¹)).symm
theorem z432 (K L : Subgroup H) [hk : K.FiniteIndex]
    {α : Type} [Finite α] (c : K → α)
    (hc : ∀ x y : K, c x = c y → x.val⁻¹ * y.val ∈ L) : L.FiniteIndex := by
  classical
  let r (x : H ⧸ L) := Quotient.out x
  let q (x : H ⧸ L) : H ⧸ K := r x
  let t (x : H ⧸ K) := Quotient.out x
  have he (x : H ⧸ L) : (t (q x))⁻¹ * r x ∈ K :=
    QuotientGroup.eq.mp (Quotient.out_eq (q x))
  let a (x : H ⧸ L) : K := ⟨_,he x⟩
  let f (x : H ⧸ L) := (q x,c (a x))
  have hin : Function.Injective f := by
    intro x y h
    obtain ⟨hq,ha⟩ := Prod.mk.inj h
    have hh := hc _ _ ha
    change ((t (q x))⁻¹ * r x)⁻¹ * ((t (q y))⁻¹ * r y) ∈ L at hh
    rw [hq] at hh
    have hxy : (r x)⁻¹ * r y ∈ L := by simpa [mul_assoc] using hh
    have heq : (r x : H ⧸ L) = (r y : H ⧸ L) := QuotientGroup.eq.mpr hxy
    simpa only [r,Quotient.out_eq] using heq
  have : Finite (H ⧸ L) := Finite.of_injective f hin
  exact Subgroup.finiteIndex_of_finite_quotient
theorem z362 {E : z9} {M : Subgroup H} [hm : M.Normal]
    (v : H → ℝ) (h : ∀ a ∈ M, pgSc E a (v a)) (g : H) (d : ℝ)
    (a : H) (ha : a ∈ M) : pgSc (fun l => pgT g E l / d) a (v (g*a*g⁻¹)) := by
  intro l
  change pgT a (pgT g E) l / d = v _ * (pgT g E l / d)
  conv_lhs => rw [← z205,show g*a=g*a*g⁻¹*g by group,z205]
  change pgT (g*a*g⁻¹) E _ / d = _
  rw [h _ (hm.conj_mem _ ha g)]
  simp only [pgT,mul_div_assoc]
theorem z679 {n : ℕ} {F : z9} (hf : z15 (n+1) F)
    {K M : Subgroup H} [hk : K.FiniteIndex] [hm : M.Normal] (ha : z58 (n+1) F K)
    {E : z9} (he : E ∈ z151 n F) (hb : z58 n E M)
    (fin : (z200 M n F hf).Finite) :
    (z590 K M (pgV E n n)).FiniteIndex := by
  classical
  let v := pgV E n n
  have acts (x : K) : ∃ χ ∈ z200 M n F hf, ∀ m : M,
      Real.exp (χ (Additive.ofMul m)) = v (x.val⁻¹*m.val*x.val) := by
    let g := x.val⁻¹
    let d := pgT g E (pgO n)
    let Y : z9 := fun l => pgT g E l / d
    have hg : g ∈ K := K.inv_mem x.property
    have hy : Y ∈ z151 n F := ((pgAct hf (z38 hf _ le_rfl _) (ha g hg)).act E he).2
    have hs (m) (hm' : m ∈ M) : pgSc Y m (v (x.val⁻¹*m*x.val)) := by
      simpa only [g,inv_inv] using z362 v hb g d m hm'
    have heq (m) (hm' : m ∈ M) : pgV Y n n m = v (x.val⁻¹*m*x.val) := by
      rw [z239,hs m hm', (z99 hf hy).norm,mul_one]
    have hu : z58 n Y M := fun m hm' => by rw [heq _ hm']; exact hs m hm'
    refine ⟨pgLog (z99 hf hy) hu, ⟨Y,hy,hu,rfl⟩,fun m => ?_⟩
    change Real.exp (Real.log (pgV Y n n m.val)) = _
    rw [Real.exp_log (z38 (z99 hf hy) _ le_rfl _),heq _ m.property]
  choose χ hχ hval using acts
  have : Finite (z200 M n F hf) := fin.to_subtype
  apply z432 K _ (fun x => (⟨χ x,hχ x⟩ : z200 M n F hf))
  intro x y eq
  refine ⟨K.mul_mem (K.inv_mem x.property) y.property,fun m hm' => ?_⟩
  let z : M := ⟨y.val*m*y.val⁻¹,hm.conj_mem _ hm' y.val⟩
  have ex := hval x z
  rw [show χ x = χ y from congrArg Subtype.val eq,hval y z] at ex
  change v (x.val⁻¹*y.val*m*(x.val⁻¹*y.val)⁻¹) = v m
  change v (y.val⁻¹*(y.val*m*y.val⁻¹)*y.val) = v (x.val⁻¹*(y.val*m*y.val⁻¹)*x.val) at ex
  rw [show x.val⁻¹*y.val*m*(x.val⁻¹*y.val)⁻¹=x.val⁻¹*(y.val*m*y.val⁻¹)*x.val by group,← ex]
  simp [mul_assoc]
def z441 (M : Subgroup H) := ∀ g h : H, g*h*(h*g)⁻¹ ∈ M
theorem z467 {b n : ℕ} {D : z53 b} (hD : z32 D)
    (hn : n < b) {F : z9} (hf : z15 (n+1) F)
    (hr : F ∈ closure (z116 D (n+1))) (M : Subgroup H) [hm : M.Normal]
    (hm' : z248 M) (hcomm : z441 M)
    (K : Subgroup H) (hk : K.FiniteIndex) (hmk : M ≤ K) (ha : z58 (n+1) F K) :
    ∃ (L : Subgroup H), L.FiniteIndex ∧ M ≤ L ∧ L ≤ K ∧ ∃ E ∈ z151 n F, z58 n E L := by
  have ha' : z58 (n+1) F M := fun x hx => ha x (hmk hx)
  obtain ⟨E,he,hb⟩ := z376 hf M ha' hm'
  let v := pgV E n n
  let L := z590 K M v
  have hle : M ≤ L := by
    intro x hx
    refine ⟨hmk hx,fun a h => ?_⟩
    rw [hm' x hx a h,mul_inv_cancel_right]
  refine ⟨L,z679 hf ha he hb (z431 hD hn hf hr hm' ha'),hle,fun _ hx => hx.1,?_⟩
  let s := z151 n F ∩ {x | ∀ m ∈ M, pgSc x m (v m)}
  have hs : ∀ g ∈ L, z180 s (pgO n) (pgT g) := by
    intro g hg
    have hh := pgAct hf (z38 hf _ le_rfl _) (ha g hg.1)
    refine ⟨hh.compact.inter_right ?_,⟨E,he,hb⟩,fun x hx => hh.norm _ hx.1,?_,?_,
      hh.cont,hh.linear⟩
    · simp only [pgSc,pgT,Set.ofPred_forall]
      repeat' apply isClosed_iInter; intro
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro x hx y hy c hc
      refine ⟨hh.blend _ hx.1 _ hy.1 c hc, fun m hm' l => ?_⟩
      change (pgT m x l + c * pgT m y l) / (1+c) = _
      rw [hx.2 m hm' l,hy.2 m hm' l]
      ring
    · intro x hx
      obtain ⟨hp,hu⟩ := hh.act x hx.1
      refine ⟨hp,hu,fun m hm' => ?_⟩
      have hh' := z362 v hx.2 g (pgT g x (pgO n)) m hm'
      rwa [hg.2 m hm'] at hh'
  have hc (g : H) (_ : g ∈ L) (h : H) (_ : h ∈ L) :
      ∃ c : ℝ, ∀ x ∈ s, ∀ l, pgT g (pgT h x) l = c * pgT h (pgT g x) l := by
    let m := h*g*(g*h)⁻¹
    refine ⟨v m,fun x hx l => ?_⟩
    rw [← z205,← z205,show h*g=m*(g*h) by unfold m; group,z205]
    exact hx.2 m (hcomm h g) _
  obtain ⟨x,hx,hx'⟩ := z458 L hs hc
  exact ⟨x,hx.1,z454.mpr hx'⟩
def pgAt (l : List H) (i : ℕ) : H := l[i]?.getD 1
def z122 {b : ℕ} (D : z53 b) (l : List H) :=
  if l.length = b then z118 D (fun i => pgAt l i.val) else 0
theorem z113 {b : ℕ} (D : z53 b) (l : List H) :
    z112 D l = z122 D l.reverse := by
  unfold z112 z80 z122
  rw [List.length_reverse]
  split
  · rename_i hl
    apply congrArg (fun z : Fin b → z11 => D z)
    funext i
    have hi : i.val < l.reverse.length := by simp [hl]
    simp only [z103,dif_pos hi,pgAt,List.getElem?_eq_getElem hi,pgB]
    rfl
  · rfl
theorem z486 {b : ℕ} {D : z53 b} (hD : z32 D)
    {l k : List H} (h : l.Perm k) (p : List H) :
    z122 D (p++l) = z122 D (p++k) := by
  induction h generalizing p with
  | nil => rfl
  | cons a _ ih => simpa [List.append_assoc] using ih (p++[a])
  | trans _ _ ih1 ih2 => exact (ih1 p).trans (ih2 p)
  | swap x y l =>
    unfold z122
    simp only [List.length_append,List.length_cons]
    split
    · rename_i hn
      let u : Fin b := ⟨p.length,by omega⟩
      let v : Fin b := ⟨p.length+1,by omega⟩
      let z := fun i : Fin b => pgAt (p ++ x::y::l) i.val
      have huv : u ≠ v := by
        intro eq
        have h : p.length = p.length+1 := congrArg Fin.val eq
        omega
      have hh : (fun i : Fin b => pgAt (p ++ y::x::l) i.val) = z ∘ Equiv.swap u v := by
        funext i
        rw [Function.comp_apply]
        by_cases hu : i=u
        · subst i; rw [Equiv.swap_apply_left]
          simp [z,u,v,pgAt]
        by_cases hv : i=v
        · subst i; rw [Equiv.swap_apply_right]
          simp [z,u,v,pgAt]
        rw [Equiv.swap_apply_of_ne_of_ne hu hv]
        have hu' : i.val ≠ p.length := fun eq => hu (Fin.ext eq)
        have hv' : i.val ≠ p.length+1 := fun eq => hv (Fin.ext eq)
        by_cases hi : i.val < p.length
        · simp only [pgAt,z,List.getElem?_append_left hi]
        · have ht : i.val-p.length = i.val-p.length-2+2 := by omega
          unfold z pgAt
          rw [List.getElem?_append_right (by omega : p.length ≤ i.val),
            List.getElem?_append_right (by omega : p.length ≤ i.val),ht]
          rfl
      rw [hh]
      exact hD.symmetric _ z
    · rfl
theorem z276 {b : ℕ} {D : z53 b} (hD : z32 D) :
    z15 b (z112 D) := by
  have pp {l k : List H} (h : l.Perm k) : z112 D l = z112 D k := by
    rw [z113,z113]
    exact z486 hD ((List.reverse_perm l).trans (h.trans (List.reverse_perm k).symm)) []
  refine ⟨?_,?_,?_,fun p => pp p,?_⟩
  · rw [z113]
    simpa [z122,pgAt,pgO,List.getElem?_eq_getElem,z118] using hD.normalized
  · intro l hl
    rw [z113,z122,if_pos (by simpa using hl)]
    exact hD.positive _
  · intro l hl
    simp [z112,z80,hl]
  · intro x y
    obtain ⟨c,hc,h⟩ := hD.comparable x y
    refine ⟨c,hc,fun l => ?_⟩
    by_cases hl : l.length+1=b
    · let i : Fin b := ⟨l.length,by omega⟩
      let z : Fin b → H := fun j => pgAt l.reverse j.val
      have eq (a : H) : z112 D (a::l) = z118 D (Function.update z i a) := by
        rw [z113,z122,if_pos (by simpa using hl)]
        apply congrArg (z118 D)
        funext j
        by_cases he : j = i
        · subst j
          simp [i,pgAt]
        · rw [Function.update_of_ne he]
          have hi : j.val ≠ l.length := fun h => he (Fin.ext h)
          have ht : j.val < l.reverse.length := by rw [List.length_reverse]; omega
          simp only [z,pgAt,List.reverse_cons,List.getElem?_append_left ht]
      rw [eq,eq]
      exact h i z
    · simp [z112,z80,hl]
theorem z681 {b : ℕ} {D : z53 b} (hD : z32 D) :
    z58 b (z112 D) ⊤ := by
  have h (g : H) (l : List H) : pgT g (z112 D) l = z112 D l := by
    unfold pgT
    rw [z113,z113]
    by_cases hl : l.length=b
    · rw [← List.map_reverse]
      simp only [z122,List.length_map,List.length_reverse,hl,↓reduceIte]
      have hx : (fun i : Fin b => pgAt (l.reverse.map (g * ·)) i.val) =
          (fun i : Fin b => g * pgAt l.reverse i.val) := by
        funext i
        have hi : i.val < l.reverse.length := by simp [hl]
        simp only [pgAt,List.getElem?_map,List.getElem?_eq_getElem hi]
        rfl
      rw [hx]
      exact hD.invariant _ _
    · simp [z122,hl]
  intro g hg l
  rw [z239,h,h,(z276 hD).norm,one_mul]
theorem z752 {b : ℕ} {D : z53 b} (hD : z32 D) (hb : 0 < b) (g : H) :
    z60 D g = pgV (z112 D) b 1 g := by
  have hp : z112 D (g :: pgO (b-1)) = z112 D (pgO (b-1) ++ [g]) :=
    (z276 hD).perm (List.perm_append_comm (l₁ := [g]) (l₂ := pgO (b-1)))
  unfold pgV
  change _ = z112 D (g :: pgO (b-1))
  rw [hp,z113,List.reverse_append,List.reverse_singleton,List.singleton_append]
  simp only [pgO,List.reverse_replicate]
  rw [z122,if_pos (by simp only [List.length_cons,List.length_replicate]; omega)]
  unfold z60
  apply congrArg (z118 D)
  funext i
  cases hi : i.val with
  | zero => simp [pgAt]
  | succ j =>
    have h : j < (List.replicate (b-1) (1:H)).length := by simp; omega
    simp [pgAt,List.getElem?_eq_getElem h]
theorem z744 : ∃ M : Subgroup H, M.Normal ∧ z248 M ∧ z441 M := by
  let A := FreeGroup (Fin 2)
  let π : A →* G := QuotientGroup.mk' (derivedSeries A 3)
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  have d (n : ℕ) : (derivedSeries A n).map π = derivedSeries G n := by
    induction n with
    | zero =>
      change (⊤ : Subgroup A).map π = ⊤
      exact Subgroup.map_top_of_surjective π sur
    | succ n ih =>
      change (⁅derivedSeries A n,derivedSeries A n⁆ : Subgroup A).map π =
        ⁅derivedSeries G n,derivedSeries G n⁆
      rw [Subgroup.map_commutator,ih]
  have h3 : derivedSeries G 3 = ⊥ := by
    rw [← d]
    apply le_bot_iff.mp
    rintro z ⟨x,hx,rfl⟩
    have hker : π.ker = derivedSeries A 3 := QuotientGroup.ker_mk' _
    exact (show x ∈ π.ker from hker.symm.le hx)
  let f : H →* G := (derivedSeries G 1).subtype
  let M := commutator H
  have ht : (⊤ : Subgroup H).map f = derivedSeries G 1 := by
    ext x
    exact ⟨fun ⟨y,_,h⟩ => h ▸ y.property,fun hx => ⟨⟨x,hx⟩,Subgroup.mem_top _,rfl⟩⟩
  have hm : M.map f = derivedSeries G 2 := by
    unfold M
    rw [commutator_def,Subgroup.map_commutator,ht,derivedSeries_succ G 1]
  have hh : ⁅M,M⁆ ≤ f.ker := by
    have hz : (⁅M,M⁆ : Subgroup H).map f = ⊥ := by
      rw [Subgroup.map_commutator,hm,← derivedSeries_succ,h3]
    intro x hx
    exact (show f x ∈ (⊥ : Subgroup G) from hz.le ⟨x,hx,rfl⟩)
  refine ⟨M,inferInstance,?_,?_⟩
  · intro x hx y hy
    have hxy := Subgroup.commutator_le.mp hh x hx y hy
    have eq : x*y*x⁻¹*y⁻¹ = (1 : H) := Subtype.ext hxy
    calc
      x*y = (x*y*x⁻¹*y⁻¹)*(y*x) := by group
      _ = y*x := by rw [eq,one_mul]
  · intro x y
    have hh' : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ M := by
      unfold M
      rw [commutator_def]
    have hxy := Subgroup.commutator_le.mp hh' x (Subgroup.mem_top _) y (Subgroup.mem_top _)
    rw [show x*y*(y*x)⁻¹ = x*y*x⁻¹*y⁻¹ by group]
    exact hxy
def z361 {L : Subgroup H} {t : ℕ} (θ : z154 L t) (P : PGP) (B : ℝ) : Prop :=
  ∀ k (g : L), P k g.val → ∀ i, |θ i (Additive.ofMul g)| ≤ B
theorem z473 {n : ℕ} {F : z9} (hf : z15 n F)
    {P : PGP} {L : Subgroup H} (hm : z244 P L)
    (B : ℝ) (h : ∀ k (g : L), P k g.val → |Real.log (pgV F n n g.val)| ≤ B) :
    z138 P (pgV F n n) 1 := by
  have hh (k x) (hx : P k x) := abs_le.mp (h k ⟨x,hm.2.1 k x hx⟩ hx)
  refine ⟨one_pos,⟨Real.exp B,Real.exp_pos _,?_⟩,Real.exp B,Real.exp_pos _,?_⟩
  · intro k x hx
    have hu : -B ≤ Real.log (pgV F n n x) := (hh k x hx).1
    rw [one_pow,← Real.exp_log (z38 hf _ le_rfl x),← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  · intro k x hx
    rw [one_pow,mul_one]
    exact (Real.log_le_iff_le_exp (z38 hf _ le_rfl x)).mp (hh k x hx).2
theorem pgFind {b : ℕ} {D : z53 b} (hD : z32 D)
    (M : Subgroup H) [M.Normal] (hm : z248 M) (hcomm : z441 M)
    (n : ℕ) (hn : n ≤ b) (F : z9) (hf : z15 n F)
    (hr : F ∈ closure (z116 D n)) (K : Subgroup H)
    (hk : K.FiniteIndex) (hmk : M ≤ K) (ha : z58 n F K) :
    ∃ (L : Subgroup H), L.FiniteIndex ∧ L ≤ K ∧ ∃ (t : ℕ) (θ : z154 L t),
      ∀ (P : PGP), z244 P L → ∀ B, z361 θ P B →
        z138 P (pgV F n n) 1 ∧ ∀ i, i ≤ n → z81 P (pgV F n i) 1 (z51 n) := by
  induction n generalizing F K with
  | zero =>
    refine ⟨K,hk,le_rfl,0,Fin.elim0,fun P _ B _ => ?_⟩
    have ht : z138 P (pgV F 0 0) 1 := by
      refine ⟨one_pos,⟨1,one_pos,?_⟩,1,one_pos,?_⟩ <;>
        intro k x hx <;> simp [z242 hf]
    exact ⟨ht,fun i hi => by rw [show i=0 by omega]; exact z195 ht⟩
  | succ n ih =>
    obtain ⟨J,hj,hmj,hjk,E,he,hb⟩ := z467 hD hn hf hr M hm hcomm K hk hmk ha
    have hE := z99 hf he
    obtain ⟨hr',h⟩ := z204 hD hn hr he.1
    obtain ⟨L,hl,hlj,t,θ,H⟩ := ih (by omega) E hE hr' J hj hmj hb
    have hlk := hlj.trans hjk
    have hF : z58 (n+1) F L := fun g hg => ha _ (hlk hg)
    have hE' : z58 n E L := fun g hg => hb _ (hlj hg)
    let η : z154 L (t+1) := Fin.cons (pgLog hf hF) θ
    refine ⟨L,hl,hlk,t+1,η,fun P hp B hη => ?_⟩
    have hθ : z361 θ P B := by
      intro k g hg i
      simpa only [η,Fin.cons_succ] using hη k g hg i.succ
    obtain ⟨hfixed,er⟩ := H P hp B hθ
    have hfn : z138 P (pgV F (n+1) (n+1)) 1 :=
      z473 hf hp B (fun k g hg => hη k g hg 0)
    refine ⟨hfn,fun i hi => ?_⟩
    have hs := z305 hf hE hF hE' hp
    have h1 := pgAsc hf hE h hs (e := fun _ => 1) (d := 1) one_pos
      hfixed (by simpa using hfn) er (fun _ _ => le_rfl) i hi
    simpa [z45] using h1
theorem z760 {L : Subgroup H} {t : ℕ} (θ : z154 L t) (s : Finset L)
    (B : ℝ) : z244 (z263 θ s B) L ∧ z361 θ (z263 θ s B) B := by
  classical
  refine ⟨⟨?_,?_,insert 1 (s.image Subtype.val),?_⟩,?_⟩
  · rintro g ⟨w,hw,_,rfl,_⟩
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he]; rfl
  · rintro k g ⟨w,_,_,rfl,_⟩
    exact w.prod.property
  · rintro k g ⟨w,hw,ha,rfl,hb⟩
    by_cases h : w.length ≤ k
    · exact ⟨_,⟨w,h,ha,rfl,hb⟩,1,Finset.mem_insert_self _ _,(mul_one _).symm⟩
    induction w using List.reverseRecOn with
    | nil => simp at h
    | append_singleton w a _ =>
      have hp : w <+: w ++ [a] := List.prefix_append w [a]
      have hs := ha a (by simp)
      simp only [List.length_append,List.length_singleton] at hw
      refine ⟨_,⟨w,by omega, fun x hx => ha x (by simp [hx]),rfl,
        fun u hu => hb u (hu.trans hp)⟩,a.val,Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨a,hs,rfl⟩),?_⟩
      rw [List.prod_append,List.prod_singleton]
      rfl
  · rintro k g ⟨w,_,_,he,hb⟩
    have hw : w.prod=g := Subtype.ext he
    rw [← hw]
    exact hb w (List.prefix_refl _)
theorem z472 (b : ℕ) (hb : 0 < b) (D : z53 b) (hD : z32 D) :
    ∃ (K : Subgroup H) (_ : K.FiniteIndex) (t p : ℕ) (θ : z154 K t),
      ∀ (letters : Finset K) (B : ℝ), ∃ C : ℕ, ∀ (L : ℕ) (g : H),
        z263 θ letters B L g → z60 D g ≤ ((C * (1 + L) ^ p : ℕ) : ℝ) := by
  classical
  obtain ⟨M,hm,ha,hc⟩ := z744
  have : M.Normal := hm
  have hf := z276 hD
  have hr : z112 D ∈ closure (z116 D b) := by
    apply subset_closure
    exact ⟨⟨hf.pos,fun p => hf.perm p⟩,0,fun _ _ => le_rfl,rfl⟩
  obtain ⟨K,hk,_,t,θ,H'⟩ := pgFind hD M ha hc b le_rfl (z112 D) hf hr ⊤
    inferInstance le_top (z681 hD)
  refine ⟨K,hk,t,z51 b,θ,fun letters B => ?_⟩
  obtain ⟨hp,ht⟩ := z760 θ letters B
  obtain ⟨c,_,hc'⟩ := ((H' _ hp _ ht).2 1 hb).up
  obtain ⟨C,hC⟩ := exists_nat_gt c
  refine ⟨C,fun L g hg => ?_⟩
  rw [z752 hD hb]
  push_cast
  have h := hc' L g hg
  rw [one_pow,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right hC.le (by positivity))
open scoped commutatorElement in
theorem z491 {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    {n : ℕ} (h : ∀ x ∈ derivedSeries X n, ∀ y ∈ derivedSeries X n,
        f x * f y = f y * f x) : derivedSeries X (n + 1) ≤ f.ker := by
  rw [derivedSeries_succ]
  refine Subgroup.commutator_le.mpr ?_
  intro x hx y hy
  rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
    map_inv, map_inv, h x hx y hy]
  group
theorem mr_ab {X Y : Type} [Group X] [CommGroup Y] (f : X →* Y) :
    derivedSeries X 1 ≤ f.ker :=
  z491 (n := 0) f (fun _ _ _ _ => mul_comm _ _)
theorem z647 {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (m : ℕ) (h : f.range ≤ derivedSeries Y m) (n : ℕ) :
    (derivedSeries X n).map f ≤ derivedSeries Y (m + n) := by
  induction n with
  | zero =>
    rintro _ ⟨x, _, rfl⟩
    exact h ⟨x, rfl⟩
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.map_commutator, Nat.add_succ, derivedSeries_succ]
    exact Subgroup.commutator_mono ih ih
theorem z741 {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (h : Function.Surjective f) (n : ℕ) :
    (derivedSeries X n).map f = derivedSeries Y n := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero]
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := h y
    exact ⟨x, Subgroup.mem_top _, rfl⟩
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.map_commutator, ih, derivedSeries_succ]
set_option maxHeartbeats 1000000 in
theorem z761 (K : Subgroup H)
    (x y : ↥(derivedSeries K 1)) : x * y = y * x := by
  let q := QuotientGroup.mk' (derivedSeries (FreeGroup (Fin 2)) 3)
  have hz : derivedSeries G 3 ≤ (⊥ : Subgroup G) := by
    rw [← z741 q (QuotientGroup.mk'_surjective _) 3]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    change q w = 1
    exact QuotientGroup.eq_one_iff _ |>.mpr hw
  let f : K →* G := (derivedSeries G 1).subtype.comp K.subtype
  have hf : f.range ≤ derivedSeries G 1 := by
    rintro _ ⟨u, rfl⟩
    exact u.val.property
  have hk : derivedSeries K 2 ≤ f.ker := by
    intro z hz'
    exact hz (z647 f 1 hf 2 ⟨z, hz', rfl⟩)
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change f x.val * f y.val = f y.val * f x.val
  apply commutatorElement_eq_one_iff_mul_comm.mp
  have hxy := hk (Subgroup.commutator_mem_commutator x.property y.property)
  rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv,
    map_inv] at hxy
  exact hxy
abbrev MRZ := Multiplicative ℤ
def mrAct (A U : Type) [CommGroup A] [Group U] :
    A →* MulAut (A → U) where
  toFun a :=
    { toFun := fun f z => f (z * a)
      invFun := fun f z => f (z * a⁻¹)
      left_inv := by intro f; funext z; simp
      right_inv := by intro f; funext z; simp
      map_mul' := by intros; rfl }
  map_one' := by
    ext f z
    change f (z * 1) = f z
    simp
  map_mul' a b := by
    ext f z
    change f (z * (a * b)) = f (z * a * b)
    rw [mul_assoc]
abbrev MRW (A U : Type) [CommGroup A] [Group U] :=
  SemidirectProduct (A → U) A (mrAct A U)
section
variable {A U X : Type} [CommGroup A] [Group U] [Group X]
def mrIn (f : A → U) : MRW A U := SemidirectProduct.inl f
def z31 (a : A) : MRW A U := SemidirectProduct.inr a
theorem z184 (f : X →* MRW A U) {x : X} (hx : x ∈ derivedSeries X 1) :
    (f x).right = 1 :=
  mr_ab (SemidirectProduct.rightHom.comp f) hx
def z271 (f : X →* MRW A U) :
    ↥(derivedSeries X 1) →* (A → U) where
  toFun x := (f x.val).left
  map_one' := by simp
  map_mul' x y := by
    simp only [Subgroup.coe_mul, map_mul, SemidirectProduct.mul_left,
      z184 f x.property, map_one, MulAut.one_apply]
theorem z546 (f : X →* MRW A U) (x : ↥(derivedSeries X 1))
    (h : z271 f x = 1) : f x.val = 1 := by
  exact SemidirectProduct.ext h (z184 f x.property)
theorem z461 (f : X →* MRW A MRZ) : derivedSeries X 2 ≤ f.ker := by
  apply z491 (n := 1)
  intro x hx y hy
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, z184 f hx, z184 f hy, map_one,
      MulAut.one_apply, mul_comm]
  · simp only [SemidirectProduct.mul_right, z184 f hx, z184 f hy]
theorem mr_D (X : Type) [Group X] (n : ℕ) :
    (derivedSeries ↥(derivedSeries X 1) n).map (derivedSeries X 1).subtype =
      derivedSeries X (1 + n) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero ↥(derivedSeries X 1), Nat.add_zero]
    apply le_antisymm
    · rintro _ ⟨x, _, rfl⟩
      exact x.property
    · intro x hx
      exact ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
  | succ n ih =>
    rw [derivedSeries_succ ↥(derivedSeries X 1) n, Subgroup.map_commutator, ih,
      Nat.add_succ, derivedSeries_succ X (1+n)]
theorem z739 (f : X →* MRW MRZ (MRW A MRZ)) :
    derivedSeries X 3 ≤ f.ker := by
  rw [show 3 = 1 + 2 by rfl, ← mr_D]
  rintro _ ⟨x, hx, rfl⟩
  apply z546 f x
  funext z
  exact z461 ((Pi.evalMonoidHom _ z).comp (z271 f)) hx
theorem z219 (a : A) (n : ℕ) :
    (z31 a : MRW A U) ^ n = z31 (a ^ n) :=
  (map_pow (SemidirectProduct.inr (φ := mrAct A U)) a n).symm
theorem z596 (v : A → U) (n : ℕ) :
    mrIn v ^ n = mrIn (v ^ n) :=
  (map_pow (SemidirectProduct.inl (φ := mrAct A U)) v n).symm
theorem z503 (a : A) (v : A → U) :
    z31 a * mrIn v * (z31 a)⁻¹ = mrIn (fun z => v (z * a)) := by
  unfold z31 mrIn
  rw [← map_inv]
  exact (SemidirectProduct.inl_aut (φ := mrAct A U) a v).symm
theorem z326 (a : A) (v : A → U) :
    z31 a * mrIn v * (z31 a)⁻¹ * (mrIn v)⁻¹ =
      mrIn (fun z => v (z * a) * (v z)⁻¹) := by
  rw [z503]
  unfold mrIn
  rw [← map_inv, ← map_mul]
  rfl
end
def z157 (i : Fin 2) : G :=
  QuotientGroup.mk' (derivedSeries (FreeGroup (Fin 2)) 3) (FreeGroup.of i)
def mrGen (i : ℕ) : H :=
  ⟨z157 0 ^ (i + 1) * z157 1 * (z157 0 ^ (i + 1))⁻¹ * (z157 1)⁻¹,
    by
      rw [derivedSeries_succ G 0, derivedSeries_zero G]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
set_option maxHeartbeats 1000000 in
theorem z424 {A : Type} [CommGroup A] (v : ℕ → MRW A MRZ) :
    ∃ f : H →* MRW A MRZ, ∀ i, f (mrGen i) = v i := by
  let u (a : MRZ) : MRW A MRZ := if a = 1 then 1 else v (a.toAdd.toNat - 1)
  let y := (z31 (Multiplicative.ofAdd (1 : ℤ)) : MRW MRZ (MRW A MRZ))
  let x := mrIn u
  let F := FreeGroup.lift (fun i : Fin 2 => if i = 0 then y else x)
  let g : G →* MRW MRZ (MRW A MRZ) := QuotientGroup.lift _ F (z739 F)
  have hy : g (z157 0) = y := by
    change F (FreeGroup.of 0) = y
    simp [F]
  have hx : g (z157 1) = x := by
    change F (FreeGroup.of 1) = x
    simp [F]
  refine ⟨(Pi.evalMonoidHom _ 1).comp (z271 g), fun i => ?_⟩
  change (g (z157 0 ^ (i + 1) * z157 1 * (z157 0 ^ (i + 1))⁻¹ *
    (z157 1)⁻¹)).left 1 = _
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, hx, hy]
  unfold y x
  rw [z219, z326]
  change u (1 * (Multiplicative.ofAdd (1 : ℤ)) ^ (i + 1)) * (u 1)⁻¹ = v i
  simp [u]
section
variable {K : Subgroup H} {t : ℕ} (θ : z154 K t)
def mrT (x : K) : Fin t → ℝ := fun i => θ i (Additive.ofMul x)
theorem z241 : mrT θ 1 = 0 := by
  funext i
  exact map_zero (θ i)
theorem z136 (x y : K) : mrT θ (x*y) = mrT θ x + mrT θ y := by
  funext i
  exact map_add (θ i) (Additive.ofMul x) (Additive.ofMul y)
theorem z236 (x : K) : mrT θ (x⁻¹) = -mrT θ x := by
  funext i
  exact map_neg (θ i) (Additive.ofMul x)
theorem z640 (x : K) (n : ℤ) : mrT θ (x^n) = (n : ℝ) • mrT θ x := by
  funext i
  change θ i (n • Additive.ofMul x) = (n : ℝ) * (θ i (Additive.ofMul x))
  rw [map_zsmul, zsmul_eq_mul]
def z16 (L : Finset K) (B : ℝ) (n : ℕ) (x : K) : Prop :=
  ∃ w : List K, w.length ≤ n ∧ (∀ z ∈ w, z ∈ L) ∧ w.prod = x ∧
    ∀ u : List K, u <+: w → ‖mrT θ u.prod‖ ≤ B
variable {θ} {L : Finset K} {B C : ℝ} {n m : ℕ} {x y : K}
theorem z16.mono (h : z16 θ L B n x) {L' : Finset K}
    (hL : L ⊆ L') (hB : B ≤ C) (hn : n ≤ m) : z16 θ L' C m x := by
  obtain ⟨w, hw, hl, he, hb⟩ := h
  exact ⟨w, hw.trans hn, fun z hz => hL (hl z hz), he, fun u hu => (hb u hu).trans hB⟩
theorem z16.one (hB : 0 ≤ B) : z16 θ L B n 1 := by
  refine ⟨[], Nat.zero_le _, by simp, rfl, ?_⟩
  intro u hu
  have h : u = [] := by simpa using hu
  simpa [h, z241] using hB
theorem z16.endBound (h : z16 θ L B n x) : ‖mrT θ x‖ ≤ B := by
  obtain ⟨w, _, _, rfl, hb⟩ := h
  exact hb w ⟨[], by simp⟩
theorem z512 {w v u : List K} (h : u <+: w ++ v) :
    u <+: w ∨ ∃ p, p <+: v ∧ u = w ++ p := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append w v) with h1 | ⟨p, hp⟩
  · exact Or.inl h1
  · rw [← hp] at h
    exact Or.inr ⟨p, (List.prefix_append_right_inj w).mp h, hp.symm⟩
theorem z16.append (h : z16 θ L B n x) (h' : z16 θ L C m y)
    {D : ℝ} (hb : B ≤ D) (hc : ‖mrT θ x‖ + C ≤ D) :
    z16 θ L D (n + m) (x*y) := by
  obtain ⟨w, hw, hl, rfl, hp⟩ := h
  obtain ⟨v, hv, hl', rfl, hp'⟩ := h'
  refine ⟨w ++ v, by simpa using Nat.add_le_add hw hv, ?_, List.prod_append, ?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (hl z) (hl' z)
  intro u hu
  rcases z512 hu with hu | ⟨p, hpv, rfl⟩
  · exact (hp u hu).trans hb
  rw [List.prod_append, z136]
  exact (norm_add_le _ _).trans ((add_le_add le_rfl (hp' p hpv)).trans hc)
theorem z16.step (h : z16 θ L B n x) (hy : y ∈ L)
    (hb : ‖mrT θ (x*y)‖ ≤ B) : z16 θ L B (n+1) (x*y) := by
  obtain ⟨w, hw, hl, rfl, hp⟩ := h
  refine ⟨w ++ [y], by simpa using hw, ?_, by simp, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact hl z h
    · simpa [List.mem_singleton.mp h] using hy
  intro u hu
  rcases z512 hu with hu | ⟨p, hpv, rfl⟩
  · exact hp u hu
  obtain ⟨q, hq⟩ := hpv
  cases p with
  | nil => simpa using hp w ⟨[], by simp⟩
  | cons a p =>
    simp only [List.cons_append, List.cons.injEq] at hq
    rcases hq with ⟨rfl, hq⟩
    cases p with
    | nil => simpa using hb
    | cons => cases hq
theorem z16.mul (h : z16 θ L B n x) (h' : z16 θ L C m y)
    (hc : 0 ≤ C) : z16 θ L (B+C) (n+m) (x*y) :=
  h.append h' (le_add_of_nonneg_right hc) (add_le_add h.endBound le_rfl)
theorem z16.loop (h : z16 θ L B n x) (h' : z16 θ L B m y)
    (he : mrT θ x = 0) : z16 θ L B (n+m) (x*y) :=
  h.append h' le_rfl (by simp [he])
def z161 (w : List K) : List K := w.reverse.map (fun a => a⁻¹)
theorem z345 (w : List K) : (z161 w).prod = w.prod⁻¹ := by
  unfold z161
  rw [List.prod_inv_reverse, List.map_reverse]
theorem z16.inverse (h : z16 θ L B n x) (hL : ∀ x ∈ L, x⁻¹ ∈ L) :
    z16 θ L (B+B) n (x⁻¹) := by
  obtain ⟨w, hw, hl, rfl, hp⟩ := h
  refine ⟨z161 w, by simpa [z161] using hw, ?_, z345 w, ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact hL a (hl a (List.mem_reverse.mp ha))
  rintro u ⟨v, hv⟩
  have he : z161 v ++ z161 u = w := by
    have hh := congrArg (z161 (K := K)) hv
    simpa [z161, List.reverse_append, List.map_reverse, List.map_map, Function.comp_def] using hh
  have hb := hp (z161 v) ⟨z161 u, he⟩
  have hw' := hp w ⟨[], by simp⟩
  rw [← he, List.prod_append, z136, z345 u, z236] at hw'
  calc
    _ = ‖mrT θ (z161 v).prod - (mrT θ (z161 v).prod + -mrT θ u.prod)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hb hw')
theorem z16.reach (h : z16 θ L B n x) : z263 θ L B n (x : H) := by
  obtain ⟨w, hw, hl, rfl, hp⟩ := h
  refine ⟨w, hw, hl, rfl, fun u hu i => ?_⟩
  exact (norm_le_pi_norm (mrT θ u.prod) i).trans (hp u hu)
end
section
variable {K : Subgroup H} {t : ℕ} {A : Type} [CommGroup A]
  {I : Type} [Fintype I]
theorem z551 (θ : z154 K t) (f : K →* MRW A MRZ)
    (x : I → K) (hx : ∀ i, f (x i) = 1) (d : I → ℤ) :
    ∃ y : K, f y = 1 ∧ mrT θ y = ∑ i, (d i : ℝ) • mrT θ (x i) := by
  classical
  suffices ∀ s : Finset I, ∃ y : K, f y = 1 ∧
      mrT θ y = ∑ i ∈ s, (d i : ℝ) • mrT θ (x i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, map_one f, by simp [z241]⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, ht⟩ := ih
    exact ⟨x i ^ d i * y, by simp [hx, hy], by rw [z136, z640, ht, Finset.sum_insert hi]⟩
set_option maxHeartbeats 1000000 in
theorem z453 (θ : z154 K t) (f : K →* MRW A MRZ)
    (x : I → K) (hx : ∀ i, f (x i) = 1) (y : K) (b : A)
    (hy : f y = z31 b) (c : I → ℝ)
    (hc : ∑ i, c i • mrT θ (x i) = mrT θ y) :
    ∃ (L : Finset K) (B : ℝ), 0 ≤ B ∧ ∀ n : ℕ, ∃ z : K,
      z16 θ L B n z ∧ f z = z31 (b^n) := by
  classical
  let d (n : ℕ) (i : I) := ⌊(n : ℝ) * c i⌋
  let e (n : ℕ) (i : I) := (n : ℝ) * c i - (d n i : ℝ)
  have he (n : ℕ) (i : I) : 0 ≤ e n i ∧ e n i ≤ 1 := by
    unfold e d
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one ((n : ℝ)*c i)]⟩
  let δ (n : ℕ) : I → ℤ := fun i => d n i - d (n+1) i
  let R (i : I) : ℤ := ⌈|c i| + 1⌉
  have hδ (n : ℕ) : δ n ∈ Finset.Icc (-R) R := by
    rw [Finset.mem_Icc]
    have h (i : I) : -(R i) ≤ δ n i ∧ δ n i ≤ R i := by
      have hR : |c i| + 1 ≤ (R i : ℝ) := Int.le_ceil _
      have h0 := he n i
      have h1 := he (n+1) i
      unfold e at h0 h1
      push_cast at h1
      have hl : -(R i : ℝ) ≤ (δ n i : ℝ) ∧ (δ n i : ℝ) ≤ (R i : ℝ) := by
        unfold δ
        push_cast
        constructor <;> linarith [le_abs_self (c i), neg_le_abs (c i)]
      exact_mod_cast hl
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  choose u hu htu using z551 θ f x hx
  let letter (a : I → ℤ) := y * u a
  let L := (Finset.Icc (-R) R).image letter
  let B := ∑ i, ‖mrT θ (x i)‖
  let T (n : ℕ) := ∑ i, e n i • mrT θ (x i)
  have hb (n : ℕ) : ‖T n‖ ≤ B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (he n i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (he n i).2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨L, B, hB, ?_⟩
  suffices ∀ n : ℕ, ∃ z : K, z16 θ L B n z ∧ f z = z31 (b^n) ∧ mrT θ z = T n by
    intro n
    obtain ⟨z, h, h', _⟩ := this n
    exact ⟨z, h, h'⟩
  intro n
  induction n with
  | zero =>
    exact ⟨1, z16.one hB, by simp [z31], by simp [T, e, d, z241]⟩
  | succ n ih =>
    obtain ⟨z, hz, hf, ht⟩ := ih
    have hstep : mrT θ (z * letter (δ n)) = T (n+1) := by
      unfold letter
      rw [z136, z136, ht, ← hc, htu]
      unfold T
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← add_smul, ← add_smul]
      congr 1
      unfold δ e
      push_cast
      ring
    refine ⟨_, hz.step (Finset.mem_image.mpr ⟨δ n, hδ n, rfl⟩) ?_, ?_, hstep⟩
    · rw [hstep]
      exact hb _
    · unfold letter
      rw [map_mul, map_mul, hf, hy, hu, mul_one, pow_succ]
      unfold z31
      rw [map_mul]
theorem z558 (θ : z154 K t) (f : K →* MRW A MRZ)
    {k : ℕ} (b : Fin k → A)
    (h : ∀ i, ∃ (L : Finset K) (B : ℝ), 0 ≤ B ∧ ∀ n : ℕ, ∃ z : K,
      z16 θ L B n z ∧ f z = z31 (b i ^ n)) :
    ∃ (L : Finset K) (B : ℝ), 0 ≤ B ∧ ∀ N : ℕ, ∀ a : Fin k → Fin N,
      ∃ z : K, z16 θ L B (k*N) z ∧
        f z = z31 (∏ i, b i ^ (a i).val) := by
  classical
  suffices ∀ s : Finset (Fin k), ∃ (L : Finset K) (B : ℝ), 0 ≤ B ∧
      ∀ N : ℕ, ∀ a : Fin k → Fin N, ∃ z : K, z16 θ L B (s.card*N) z ∧
        f z = z31 (∏ i ∈ s, b i ^ (a i).val) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, 0, le_rfl, fun _ _ => ⟨1, z16.one le_rfl, by simp [z31]⟩⟩
  | @insert i s hi ih =>
    obtain ⟨L, B, hB, hh⟩ := ih
    obtain ⟨L', C, hC, hh'⟩ := h i
    refine ⟨L' ∪ L, C+B, add_nonneg hC hB, fun N a => ?_⟩
    obtain ⟨z, hz, hf⟩ := hh N a
    obtain ⟨w, hw, hg⟩ := hh' (a i).val
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm,
      Finset.prod_insert hi]
    refine ⟨w*z, ?_, ?_⟩
    · exact (hw.mono Finset.subset_union_left le_rfl (a i).isLt.le).mul
        (hz.mono Finset.subset_union_right le_rfl le_rfl) hB
    · rw [map_mul, hg, hf]
      unfold z31
      rw [map_mul]
end
section
variable {K : Subgroup H} {t : ℕ} {θ : z154 K t}
    {L : Finset K} {B : ℝ} {n : ℕ} {x : K}
theorem z304 (hp : z16 θ L B n x)
    (ht : mrT θ x = 0) (d : ℕ) :
    z16 θ L B (n*d) (x^d) ∧ mrT θ (x^d) = 0 := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact ⟨z16.one ((norm_nonneg _).trans hp.endBound), z241 _⟩
  | succ d ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ⟨ih.1.loop hp ih.2, by rw [z136, ih.2, ht, add_zero]⟩
theorem z434 (hp : z16 θ L B n x)
    (hi : z16 θ L B n (x⁻¹)) (ht : mrT θ x = 0) (d : ℤ) :
    z16 θ L B (n*d.natAbs) (x^d) ∧ mrT θ (x^d) = 0 := by
  cases d with
  | ofNat d => simpa using z304 hp ht d
  | negSucc d =>
    simpa [zpow_negSucc, inv_pow] using
      z304 hi (by simp [z236, ht]) (d+1)
theorem z506 (z : MRZ) (d : ℤ) : (z ^ d).toAdd = d • z.toAdd := rfl
set_option maxHeartbeats 1000000 in
theorem z422 {X A : Type} [CommGroup X] (inc : X →* K)
    (hi : Function.Injective inc) (test : X →* (A → MRZ))
    {r : ℕ} (w : Fin r → X) (p : Fin r → A) (v : ℤ) (hv : v ≠ 0)
    (htest : ∀ i j, (test (w i) (p j)).toAdd = if i = j then v else 0)
    (hB : 0 ≤ B) (hw : ∀ i, z16 θ L B n (inc (w i)) ∧
      z16 θ L B n ((inc (w i))⁻¹) ∧ mrT θ (inc (w i)) = 0) :
    ∃ ι : z2 r →* H, Function.Injective ι ∧
      ∀ (l : ℕ) (g : H), g ∈ ball ι l → z263 θ L B (n*l) g := by
  classical
  let j : z2 r →* X :=
    { toFun := fun a => ∏ i, w i ^ (a.toAdd i)
      map_one' := by simp
      map_mul' := by
        intro a b
        simp [zpow_add, Finset.prod_mul_distrib] }
  have he (a : z2 r) (i : Fin r) :
      (test (j a) (p i)).toAdd = (a.toAdd i) * v := by
    change (test (∏ u, w u ^ (a.toAdd u)) (p i)).toAdd = _
    rw [map_prod, Finset.prod_apply, Finset.prod_eq_single i]
    · rw [map_zpow, Pi.pow_apply, z506, htest, if_pos rfl,
        zsmul_eq_mul]
      simp
    · intro u _ hui
      apply Multiplicative.toAdd.injective
      rw [map_zpow, Pi.pow_apply, z506, htest, if_neg hui]
      simp
    · simp
  have hj : Function.Injective j := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    funext i
    apply mul_right_cancel₀ hv
    rw [← he, ← he, hab]
  refine ⟨K.subtype.comp (inc.comp j), Subtype.val_injective.comp (hi.comp hj), ?_⟩
  rintro l _ ⟨a, ha, rfl⟩
  have h (s : Finset (Fin r)) :
      z16 θ L B (n * ∑ i ∈ s, (a.toAdd i).natAbs)
        (inc (∏ i ∈ s, w i ^ (a.toAdd i))) ∧
        mrT θ (inc (∏ i ∈ s, w i ^ (a.toAdd i))) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, map_one]
      exact ⟨z16.one hB, z241 _⟩
    | @insert i s hs ih =>
      obtain ⟨hp, ht⟩ := z434 (hw i).1 (hw i).2.1 (hw i).2.2 (a.toAdd i)
      rw [Finset.sum_insert hs, Nat.mul_add, Finset.prod_insert hs, map_mul, map_zpow]
      exact ⟨hp.loop ih.1 ht, by rw [z136, ht, ih.2, add_zero]⟩
  exact ((h Finset.univ).1.mono (Finset.Subset.refl _) le_rfl
    (Nat.mul_le_mul_left n ha)).reach
theorem mr_sym (L : Finset K) : ∃ L' : Finset K,
    L ⊆ L' ∧ ∀ x ∈ L', x⁻¹ ∈ L' := by
  classical
  refine ⟨L ∪ L.image Inv.inv, Finset.subset_union_left, ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_union_left _ (by simpa using hy)
theorem z275 (hL : ∀ x ∈ L, x⁻¹ ∈ L)
    (hB : 0 ≤ B) (hp : z16 θ L B n x) {m : K} (hm : m ∈ L)
    (ht : mrT θ m = 0) :
    z16 θ L (B+B+B) (n+1+n) (x*m*x⁻¹) ∧
    mrT θ (x*m*x⁻¹) = 0 := by
  have h := hp.step hm (by simpa [z136, ht] using hp.endBound)
  exact ⟨by simpa only [← add_assoc] using h.mul (hp.inverse hL) (add_nonneg hB hB),
    by simp [z136, z236, ht]⟩
end
abbrev MRA (k : ℕ) := Option (Fin k) → MRZ
def z114 {k : ℕ} (i : Option (Fin k)) : MRA k :=
  fun j => if j = i then Multiplicative.ofAdd (1 : ℤ) else 1
def z147 {k : ℕ} : MRA k → MRZ :=
  fun a => if a = 1 then Multiplicative.ofAdd (1 : ℤ) else 1
def z143 {k N : ℕ} (d : Fin k → ℕ) (a : Fin k → Fin N) : MRA k :=
  ∏ i, (z114 (some i) ^ d i) ^ (a i).val
theorem z426 {k N : ℕ} (d : Fin k → ℕ) (a : Fin k → Fin N) (i : Fin k) :
    (z143 d a (some i)).toAdd = ((a i).val : ℤ) * (d i : ℤ) := by
  unfold z143
  rw [Finset.prod_apply, Finset.prod_eq_single i]
  · simp [z114]
  · intro j _ hji
    simp [z114, Ne.symm hji]
  · simp
theorem z485 {k N : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) :
    Function.Injective (z143 (N := N) d) := by
  intro a b he
  funext i
  apply Fin.ext
  have h : ((a i).val : ℤ) * (d i : ℤ) = ((b i).val : ℤ) * (d i : ℤ) := by
    rw [← z426, ← z426, he]
  have hi : (d i : ℤ) ≠ 0 := by exact_mod_cast (hd i).ne'
  exact_mod_cast mul_right_cancel₀ hi h
theorem mr_lit {k N : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i)
    (a b : Fin k → Fin N) (u v : ℕ) (hu : 0 < u) :
    let z := (z143 d b)⁻¹ * z143 d a
    (((z147 ^ v) (z * z114 none ^ u) * ((z147 ^ v) z)⁻¹).toAdd) =
      if a = b then -(v : ℤ) else 0 := by
  classical
  let z := (z143 d b)⁻¹ * z143 d a
  have h1 : z * z114 none ^ u ≠ 1 := by
    have h0 (w : Fin k → Fin N) : z143 d w none = 1 := by
      simp [z143, Finset.prod_apply, z114]
    intro he
    have hh := congrArg (fun x : MRA k => (x none).toAdd) he
    simp [z, h0, z114] at hh
    omega
  have h2 : z = 1 ↔ a = b := by
    constructor
    · intro he
      apply z485 d hd
      calc
        z143 d a = z143 d b * z := by unfold z; group
        _ = z143 d b := by rw [he, mul_one]
    · intro he
      simp [z, he]
  change (((z147 ^ v) (z * z114 none ^ u) * ((z147 ^ v) z)⁻¹).toAdd) = _
  rw [Pi.pow_apply, Pi.pow_apply]
  have hh : z147 (z * z114 none ^ u) = 1 := if_neg h1
  rw [hh]
  by_cases he : a = b
  · simp [z147, h2.mpr he, he]
  · simp [z147, mt h2.mp he, he]
section
variable {K : Subgroup H} {t k : ℕ}
set_option maxHeartbeats 1000000 in
theorem z650 (θ : z154 K t)
    (f : K →* MRW (MRA k) MRZ) (d : Fin k → ℕ) (hd : ∀ i, 0 < d i)
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (x y : K) (hx : f x = z31 (z114 none ^ u)) (hy : f y = mrIn (z147 ^ v))
    (L : Finset K) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ N : ℕ, ∀ a : Fin k → Fin N,
      ∃ z : K, z16 θ L B (k*N) z ∧ f z = z31 (z143 d a)) :
    ∃ (letters : Finset K) (C : ℝ) (a N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      ∃ (r : ℕ) (ι : z2 r →* H), Function.Injective ι ∧ N ^ k ≤ r ∧
        ∀ (l : ℕ) (g : H), g ∈ ball ι l → z263 θ letters C (a * N * l) g := by
  classical
  let m := x*y*x⁻¹*y⁻¹
  have hm : m ∈ derivedSeries K 1 := by
    rw [derivedSeries_succ K 0, derivedSeries_zero K]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have ht : mrT θ m = 0 := by
    simp only [m, z136, z236]
    abel
  obtain ⟨L', hsub, hsym⟩ := mr_sym (insert m L)
  have hm' : m ∈ L' := hsub (Finset.mem_insert_self _ _)
  refine ⟨L', B+B+B, k+1+k, 1, fun N hN => ?_⟩
  let r := Fintype.card (Fin k → Fin N)
  let e : Fin r ≃ (Fin k → Fin N) := (Fintype.equivFin _).symm
  have hr : N ^ k ≤ r := by simp [r]
  choose z hz hf using fun i => hp N (e i)
  let D := derivedSeries K 1
  letI : CommGroup ↥D :=
    { (inferInstance : Group ↥D) with mul_comm := z761 K }
  let w (i : Fin r) : ↥D :=
    ⟨z i * m * (z i)⁻¹, (inferInstance : D.Normal).conj_mem m hm (z i)⟩
  let p (i : Fin r) := (z143 d (e i))⁻¹
  have he (i j : Fin r) :
      (z271 f (w i) (p j)).toAdd = if i = j then -(v : ℤ) else 0 := by
    change ((f (z i * (x*y*x⁻¹*y⁻¹) * (z i)⁻¹)).left (p j)).toAdd = _
    simp only [map_mul, map_inv, hf, hx, hy]
    rw [z326, z503]
    have hh := mr_lit d hd (e i) (e j) u v hu
    simpa only [e.injective.eq_iff] using! hh
  have hw (i : Fin r) : z16 θ L' (B+B+B) ((k+1+k)*N) (D.subtype (w i)) ∧
      z16 θ L' (B+B+B) ((k+1+k)*N) ((D.subtype (w i))⁻¹) ∧
      mrT θ (D.subtype (w i)) = 0 := by
    have hg := (hz i).mono (show L ⊆ L' from
      fun a ha => hsub (Finset.mem_insert_of_mem ha)) le_rfl le_rfl
    have hn : k*N+1+k*N ≤ (k+1+k)*N := by rw [Nat.add_mul, Nat.succ_mul]; omega
    obtain ⟨h1, h2⟩ := z275 hsym hB hg hm' ht
    refine ⟨h1.mono (Finset.Subset.refl _) le_rfl hn, ?_, h2⟩
    have h3 := (z275 hsym hB hg (hsym _ hm') (by simp [z236, ht])).1
    change z16 θ L' _ _ ((z i * m * (z i)⁻¹)⁻¹)
    rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
    exact h3.mono (Finset.Subset.refl _) le_rfl hn
  obtain ⟨ι, hi, hreach⟩ := z422 (θ := θ) (L := L') (n := (k+1+k)*N)
    D.subtype Subtype.val_injective (z271 f) w p (-(v : ℤ)) (by omega) he
    (add_nonneg (add_nonneg hB hB) hB) hw
  exact ⟨r, ι, hi, hr, hreach⟩
end
theorem z745 {t : ℕ} (a : ℕ → Fin t → ℝ) :
    ∃ N : ℕ, ∀ j : ℕ, ∃ c : Fin N → ℝ, ∑ i, c i • a i.val = a j := by
  classical
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := ℝ) (Set.range a)).mp (IsNoetherian.noetherian _)
  choose g hg using fun v : ↥s => (show ∃ i, a i = v.val from hs v.property)
  obtain ⟨N, hN⟩ := (Finset.univ.image g).exists_nat_subset_range
  have hle : Submodule.span ℝ (s : Set (Fin t → ℝ)) ≤
      Submodule.span ℝ (Set.range (fun i : Fin N => a i.val)) := by
    apply Submodule.span_mono
    intro v hv
    let w : ↥s := ⟨v, hv⟩
    have h : g w < N := Finset.mem_range.mp (hN (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
    exact ⟨⟨g w, h⟩, hg w⟩
  refine ⟨N, fun j => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  apply hle
  rw [← he]
  exact Submodule.subset_span ⟨j, rfl⟩
set_option maxHeartbeats 1000000 in
theorem z437 (K : Subgroup H) (hK : K.FiniteIndex)
    (t : ℕ) (θ : z154 K t) (k : ℕ) :
    ∃ (letters : Finset K) (B : ℝ) (a N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      ∃ (r : ℕ) (ι : z2 r →* H), Function.Injective ι ∧ N ^ k ≤ r ∧
        ∀ (l : ℕ) (g : H), g ∈ ball ι l → z263 θ letters B (a * N * l) g := by
  classical
  choose d hd _hm hm using fun j =>
    Subgroup.exists_pow_mem_of_index_ne_zero (H := K) Subgroup.index_ne_zero_of_finite (mrGen j)
  let h (j : ℕ) : K := ⟨(mrGen j) ^ d j, hm j⟩
  obtain ⟨N, hN⟩ := z745 (fun j => mrT θ (h (j+2)))
  let q (i : Fin k) := N + i.val + 2
  have hq : Function.Injective q := by
    intro i j hij
    apply Fin.ext
    unfold q at hij
    omega
  let b (i : Fin k) := (z114 (some i) : MRA k)
  let v (j : ℕ) : MRW (MRA k) MRZ :=
    if j = 0 then z31 (z114 none)
    else if j = 1 then mrIn z147
    else if hj : ∃ i, q i = j then z31 (b hj.choose) else 1
  obtain ⟨g, hg⟩ := z424 v
  let f := g.comp K.subtype
  have hf (j : ℕ) : f (h j) = (v j) ^ (d j) := by
    change g (mrGen j ^ d j) = _
    rw [map_pow, hg]
  let x (i : Fin N) := h (i.val+2)
  have hx (i : Fin N) : f (x i) = 1 := by
    have he : ¬ ∃ j, q j = i.val + 2 := by
      rintro ⟨j, he⟩
      unfold q at he
      omega
    unfold x
    rw [hf]
    unfold v
    have h0 : i.val + 2 ≠ 0 := by omega
    have h1 : i.val + 2 ≠ 1 := by omega
    rw [if_neg h0, if_neg h1, dif_neg he, one_pow]
  let p (i : Fin k) := d (q i)
  have hp (i : Fin k) : f (h (q i)) = z31 (b i ^ p i) := by
    have he : ∃ j, q j = q i := ⟨i, rfl⟩
    have hz : q i ≠ 0 := by unfold q; omega
    have ho : q i ≠ 1 := by unfold q; omega
    rw [hf, show v (q i) = z31 (b i) by
      unfold v
      rw [if_neg hz, if_neg ho, dif_pos he, hq he.choose_spec], z219]
  obtain ⟨L, B, hB, hpath⟩ := z558 θ f (fun i => b i ^ p i) (by
    intro i
    obtain ⟨c, hc⟩ := hN (N+i.val)
    exact z453 θ f x hx _ _ (hp i) c hc)
  have hu : f (h 0) = z31 (z114 none ^ d 0) := by
    rw [hf, show v 0 = z31 (z114 none) by simp [v], z219]
  have hv : f (h 1) = mrIn (z147 ^ d 1) := by
    rw [hf, show v 1 = mrIn z147 by simp [v], z596]
  exact z650 θ f p (fun i => hd (q i)) (d 0) (d 1) (hd 0) (hd 1)
    (h 0) (h 1) hu hv L B hB hpath
def z77 {d s : ℕ} (k : ℕ) (x : Fin s → z1 d) : Prop :=
  ∀ i, (x i).totalDegree ≤ k
def z225 {d s : ℕ} (L : ℕ)
    (t : Module.End (z1 d) (Fin s → z1 d)) : Prop :=
  ∀ k x, z77 k x → z77 (k + L) (t x)
theorem z435 {d s : ℕ}
    (J N : Submodule (z1 d) (Fin s → z1 d))
    (q : z1 d) (hq : q ≠ 0)
    (hJN : J ≤ N) (hkill : ∀ x ∈ N, q • x ∈ J)
    (hsat : ∀ c : z1 d, c ≠ 0 → ∀ x, c • x ∈ N → x ∈ N) :
    N ⊓ (J ⊔ LinearMap.range
      (q • (LinearMap.id : Module.End (z1 d) (Fin s → z1 d)))) = J := by
  refine le_antisymm ?_ (le_inf hJN le_sup_left)
  intro x hx
  obtain ⟨y, hy, z, ⟨w, hw⟩, rfl⟩ := Submodule.mem_sup.mp hx.2
  apply J.add_mem hy
  have hz : z ∈ N := by
    simpa using N.sub_mem hx.1 (hJN hy)
  change q • w = z at hw
  rw [← hw] at hz ⊢
  exact hkill w (hsat q hq w hz)
def z314 {d s : ℕ} {ι : Type} (inv : ι → ι)
    (t : ι → Module.End (z1 d) (Fin s → z1 d)) (x : Fin s → z1 d) : Prop :=
  (∃ i j y, x = t i (t j y) - t j (t i y)) ∨
  (∃ i y, x = t i (t (inv i) y) - y)
def z84 {d s : ℕ} {ι : Type} (inv : ι → ι)
    (t : ι → Module.End (z1 d) (Fin s → z1 d)) :
    Submodule (z1 d) (Fin s → z1 d) :=
  sInf {K | (∀ x, z314 inv t x → x ∈ K) ∧ ∀ i, ∀ x ∈ K, t i x ∈ K}
theorem z153 {d s : ℕ} {ι : Type} (inv : ι → ι)
    (t : ι → Module.End (z1 d) (Fin s → z1 d)) :
    (∀ x, z314 inv t x → x ∈ z84 inv t) ∧
    (∀ i, ∀ x ∈ z84 inv t, t i x ∈ z84 inv t) := by
  constructor
  · intro x hx
    exact Submodule.mem_sInf.mpr (fun _ hK => hK.1 x hx)
  · intro i x hx
    exact Submodule.mem_sInf.mpr fun K hK => hK.2 i _ (Submodule.mem_sInf.mp hx K hK)
theorem z514 {d s : ℕ} (K : Submodule (z1 d) (Fin s → z1 d))
    (a : Module.End (z1 d) (Fin s → z1 d))
    (h : ∀ x, z77 0 x → a x ∈ K) (y) : a y ∈ K := by
  have he : y = ∑ i, y i • (Pi.single i 1 : Fin s → z1 d) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum]
  refine K.sum_mem fun i _ => ?_
  rw [map_smul]
  apply K.smul_mem
  apply h
  intro j
  simp only [Pi.single_apply]
  split <;> simp
theorem z530 {d s L : ℕ} {ι : Type} (inv : ι → ι)
    (t : ι → Module.End (z1 d) (Fin s → z1 d))
    (ht : ∀ i, z225 L (t i))
    (K : Submodule (z1 d) (Fin s → z1 d))
    (h : ∀ x ∈ z84 inv t, z77 (L + L) x → x ∈ K)
    (hst : ∀ i, ∀ x ∈ K, t i x ∈ K) : z84 inv t ≤ K := by
  unfold z84
  apply sInf_le
  refine ⟨?_, hst⟩
  have hd (i j) (x) (hx : z77 0 x) : z77 (L + L) (t i (t j x)) := by
    simpa using ht i _ _ (ht j 0 x hx)
  intro x hx
  rcases hx with ⟨i, j, y, rfl⟩ | ⟨i, y, rfl⟩
  · refine z514 K ((t i).comp (t j) - (t j).comp (t i)) ?_ y
    intro z hz
    apply h _ ((z153 inv t).1 _ (Or.inl ⟨i, j, z, rfl⟩))
    intro k
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hd i j z hz k) (hd j i z hz k))
  · refine z514 K ((t i).comp (t (inv i)) - LinearMap.id) ?_ y
    intro z hz
    apply h _ ((z153 inv t).1 _ (Or.inr ⟨i, z, rfl⟩))
    intro k
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hd i (inv i) z hz k) ((hz k).trans (Nat.zero_le _)))
abbrev z13 (d s : ℕ) := Fin s → z1 d
abbrev PMat (d s : ℕ) := Matrix (Fin s) (Fin s) (z1 d)
theorem z354 {d : ℕ} {ι : Type} (f : ι → z1 d)
    (U : Finset ι) (k : ℕ) (h : ∀ i ∈ U, (f i).totalDegree ≤ k) :
    (∑ i ∈ U, f i).totalDegree ≤ k := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (h _ (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))
theorem z222 {d : ℕ} (x y : z1 d) :
    (x*y).totalDegree ≤ x.totalDegree + y.totalDegree := by
  exact MvPolynomial.totalDegree_mul x y
theorem z631 {d : ℕ} {ι : Type} (f : ι → z1 d)
    (U : Finset ι) (k : ℕ) (h : ∀ i, (f i).totalDegree ≤ k) :
    (∏ i ∈ U, f i).totalDegree ≤ U.card * k := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm (U.card * k)]
    exact (z222 _ _).trans (Nat.add_le_add (h a) ih)
theorem z619 {d s : ℕ} (A : PMat d s) (k : ℕ)
    (h : ∀ i j, (A i j).totalDegree ≤ k) : A.det.totalDegree ≤ s * k := by
  classical
  rw [Matrix.det_apply]
  apply z354
  intro σ _
  have he : (∏ i, A (σ i) i).totalDegree ≤ s * k := by
    simpa using z631 (fun i => A (σ i) i) Finset.univ k (fun i => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simpa [hσ] using he
def pCol {d s : ℕ} (A : PMat d s) (j : Fin s) : z13 d s :=
  fun i => A i j
def pGood {d s : ℕ} (J : Submodule (z1 d) (z13 d s))
    (L : ℕ) (S : Finset (Fin s)) (A : PMat d s) : Prop :=
  A.det ≠ 0 ∧ (∀ j ∈ S, pCol A j ∈ J) ∧
    ∀ j, z77 ((S.card + 2) * L) (pCol A j)
theorem pBest {d s : ℕ} (J : Submodule (z1 d) (z13 d s))
    (L : ℕ) :
    ∃ (S : Finset (Fin s)) (A : PMat d s), pGood J L S A ∧
      ∀ y ∈ J, z77 ((S.card + 2) * L + L) y →
        ∀ j ∉ S, (A.updateCol j y).det = 0 := by
  classical
  let X := Finset.univ.filter (fun S : Finset (Fin s) => ∃ A, pGood J L S A)
  have hX : X.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, ?_, ?_, ?_⟩⟩
    · simp
    · simp
    · intro j i
      simp only [pCol, Matrix.one_apply]
      split <;> simp
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image X Finset.card hX
  obtain ⟨A, hA⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨S, A, hA, ?_⟩
  intro y hy hd j hj
  by_contra hn
  have hx : insert j S ∈ X := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.updateCol j y, hn, ?_, ?_⟩
    · intro k hk
      by_cases he : k = j
      · subst k
        have heq : pCol (A.updateCol j y) j = y := by
          funext i
          simp [pCol]
        exact heq.symm ▸ hy
      · have heq : pCol (A.updateCol j y) k = pCol A k := by
          funext i
          simp [pCol, he]
        rw [heq]
        exact hA.2.1 k ((Finset.mem_insert.mp hk).resolve_left he)
    · intro k i
      rw [Finset.card_insert_of_notMem hj, show (S.card + 1 + 2) * L =
        (S.card + 2) * L + L by ring]
      by_cases he : k = j
      · subst k
        simpa [pCol, Matrix.updateCol_apply] using hd i
      · simpa [pCol, Matrix.updateCol_apply, he, Ne.symm he] using
          (hA.2.2 k i).trans (Nat.le_add_right _ L)
  have h := hmax _ hx
  rw [Finset.card_insert_of_notMem hj] at h
  omega
def z287 {d s : ℕ} (S : Finset (Fin s)) (A : PMat d s) :
    Submodule (z1 d) (z13 d s) where
  carrier := {x | ∀ j ∉ S, (A.cramer x) j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j hj
    rw [map_add, Pi.add_apply, hx j hj, hy j hj, add_zero]
  smul_mem' := by
    intro c x hx j hj
    rw [map_smul, Pi.smul_apply, hx j hj, smul_zero]
theorem pSat {d s : ℕ} (S : Finset (Fin s)) (A : PMat d s)
    (c : z1 d) (hc : c ≠ 0) (x) (hx : c • x ∈ z287 S A) :
    x ∈ z287 S A := by
  intro j hj
  have h := hx j hj
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc
set_option maxHeartbeats 800000 in
theorem pAdj {d s : ℕ} (S : Finset (Fin s)) (A : PMat d s)
    (K : Submodule (z1 d) (z13 d s))
    (hk : ∀ i ∈ S, pCol A i ∈ K) (x) (hx : x ∈ z287 S A) :
    A.det • x ∈ K := by
  have he : A.det • x = A.mulVec (A.cramer x) := by
    exact (Matrix.mulVec_cramer A x).symm
  have hu (u : z13 d s) : A.mulVec u = ∑ i, u i • pCol A i := by
    funext j
    rw [Finset.sum_apply]
    change (∑ i, A j i * u i) = _
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [he, hu]
  refine K.sum_mem fun i _ => ?_
  by_cases hi : i ∈ S
  · exact K.smul_mem _ (hk i hi)
  · rw [hx i hi, zero_smul]
    exact K.zero_mem
set_option maxHeartbeats 800000 in
theorem z749 {d s L : ℕ} {ι : Type} (inv : ι → ι)
    (t : ι → Module.End (z1 d) (z13 d s)) (ht : ∀ i, z225 L (t i)) :
    ∃ (N : Submodule (z1 d) (z13 d s)) (q : z1 d), q ≠ 0 ∧
      q.totalDegree ≤ s * ((s + 2) * L) ∧ z84 inv t ≤ N ∧
      (∀ x ∈ N, q • x ∈ z84 inv t) ∧
      (∀ c : z1 d, c ≠ 0 → ∀ x, c • x ∈ N → x ∈ N) ∧
      (∀ i, ∀ x ∈ N, t i x ∈ N) := by
  classical
  let J := z84 inv t
  obtain ⟨S, A, hA, hmax⟩ := pBest J L
  let N := z287 S A
  have hh (y) (hy : y ∈ J) (hd : z77 ((S.card + 2) * L + L) y) : y ∈ N := by
    intro j hj
    have h := hmax y hy hd j hj
    rw [Matrix.cramer_apply]
    exact h
  have hs (i) (x) (hx : x ∈ N) : t i x ∈ N := by
    apply pSat S A A.det hA.1
    rw [← map_smul]
    refine pAdj S A (N.comap (t i)) ?_ x hx
    intro k hk
    exact hh _ ((z153 inv t).2 i _ (hA.2.1 k hk))
      (ht i _ _ (hA.2.2 k))
  have hJN : J ≤ N := by
    refine z530 inv t ht N ?_ hs
    intro y hy hd
    apply hh y hy
    intro j
    exact (hd j).trans (by rw [Nat.add_mul, two_mul]; omega)
  refine ⟨N, A.det, hA.1, ?_, hJN, pAdj S A J hA.2.1, pSat S A, hs⟩
  have hsc : S.card ≤ s := by simpa using Finset.card_le_univ S
  exact z619 A ((s + 2) * L) fun i j =>
    (hA.2.2 j i).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hsc 2))
theorem z353 {r : ℕ} {G' : Type} [Group G'] (g : Fin r → G')
    (hc : ∀ i j, Commute (g i) (g j)) :
    ∃ T : z2 r →* G', ∀ i, T (z8 i) = g i := by
  classical
  suffices ∀ S : Finset (Fin r), ∃ T : z2 r →* G',
      (∀ j, T (z8 j) = if j ∈ S then g j else 1) ∧
      (∀ a j, Commute (T a) (g j)) by
    obtain ⟨T, hT, _⟩ := this Finset.univ
    exact ⟨T, fun i => by simpa using hT i⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, ?_⟩
    · simp
    · intro a j
      exact Commute.one_left _
  | @insert i S hi ih =>
    obtain ⟨T, hT, hcT⟩ := ih
    let F : z2 r →* G' := {
      toFun := fun a => T a * (g i) ^ (a.toAdd i)
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [map_mul, show (a*b).toAdd i = a.toAdd i + b.toAdd i from rfl, zpow_add]
        calc
          _ = T a * ((T b * g i ^ (a.toAdd i)) * g i ^ (b.toAdd i)) := by
            simp only [mul_assoc]
          _ = _ := by rw [((hcT b i).zpow_right _).eq]; simp only [mul_assoc] }
    refine ⟨F, ?_, ?_⟩
    · intro j
      change T (z8 j) * g i ^ ((z8 j).toAdd i) = _
      rw [hT]
      by_cases he : i = j
      · subst j
        simp [z8, hi]
      · simp [z8, he, Ne.symm he]
    · intro a j
      exact (hcT a j).mul_left ((hc i j).zpow_left _)
theorem pAll {r : ℕ} (P : z2 r → Prop)
    (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b))
    (hi : ∀ a, P a → P a⁻¹) (hs : ∀ j, P (z8 j)) :
    ∀ a, P a := by
  classical
  have hn (j : Fin r) (n : ℕ) : P (z8 j ^ n) := by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hm _ _ ih (hs j)
  have hz (j : Fin r) (z : ℤ) : P (z8 j ^ z) := by
    cases z with
    | ofNat n => simpa using hn j n
    | negSucc n => simpa [zpow_negSucc] using hi _ (hn j (n + 1))
  intro a
  have hprod (S : Finset (Fin r)) : P (∏ i ∈ S, (z8 i) ^ (a.toAdd i)) := by
    induction S using Finset.induction_on with
    | empty => simpa using h1
    | @insert i S hi ih => rw [Finset.prod_insert hi]; exact hm _ _ (hz _ _) ih
  have he : (∏ i, (z8 i) ^ (a.toAdd i)) = a := by
    apply Multiplicative.toAdd.injective
    funext j
    simp [z8, Finset.sum_apply, apply_ite]
  exact he ▸ hprod Finset.univ
theorem pInter {r : ℕ} {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (T : z2 r →* (M ≃ₗ[R] M)) (U : z2 r →* (N ≃ₗ[R] N))
    (f : M →ₗ[R] N) (h : ∀ i x, f (T (z8 i) x) = U (z8 i) (f x)) :
    ∀ a x, f (T a x) = U a (f x) := by
  refine pAll (fun a => ∀ x, f (T a x) = U a (f x)) ?_ ?_ ?_ h
  · intro x
    simp
  · intro a b ha hb x
    rw [map_mul, map_mul]
    exact (ha (T b x)).trans (congrArg (U a) (hb x))
  · intro a ha x
    apply (U a).injective
    rw [← ha, map_inv, map_inv]
    change f (T a ((T a).symm x)) = U a ((U a).symm (f x))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
abbrev z55 (r : ℕ) := Fin r × Bool
def pInv {r : ℕ} (i : z55 r) : z55 r := (i.1, !i.2)
def z48 {r : ℕ} (i : z55 r) : z2 r :=
  if i.2 then z8 i.1 else (z8 i.1)⁻¹
theorem z658 {r : ℕ} (i : z55 r) :
    z48 (pInv i) = (z48 i)⁻¹ := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [z48, pInv]
set_option maxHeartbeats 800000 in
theorem pQact {d s r : ℕ}
    (t : z55 r → Module.End (z1 d) (z13 d s))
    (K : Submodule (z1 d) (z13 d s)) (hle : z84 pInv t ≤ K)
    (hst : ∀ i, ∀ x ∈ K, t i x ∈ K) :
    ∃ T : z2 r →* ((z13 d s ⧸ K) ≃ₗ[z1 d] (z13 d s ⧸ K)),
      ∀ i x, T (z48 i) (K.mkQ x) = K.mkQ (t i x) := by
  let f (i : z55 r) : Module.End (z1 d) (z13 d s ⧸ K) :=
    K.mapQ K (t i) (fun x hx => hst i x hx)
  have hf (i : z55 r) (x) : f i (K.mkQ x) = K.mkQ (t i x) := rfl
  have hzero (x y : z13 d s) (h : z314 pInv t (x - y)) : K.mkQ x = K.mkQ y := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero K).mpr (hle ((z153 pInv t).1 _ h))
  have hpair (i) : (f i).comp (f (pInv i)) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    exact hzero _ _ (Or.inr ⟨i, x, rfl⟩)
  let g (j : Fin r) : (z13 d s ⧸ K) ≃ₗ[z1 d] (z13 d s ⧸ K) := {
    toLinearMap := f (j, true)
    invFun := f (j, false)
    left_inv := fun y => LinearMap.congr_fun (hpair (j, false)) y
    right_inv := fun y => LinearMap.congr_fun (hpair (j, true)) y }
  have hc (i j : Fin r) : Commute (g i) (g j) := by
    change g i * g j = g j * g i
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    change K.mkQ (t (i, true) (t (j, true) x)) = K.mkQ (t (j, true) (t (i, true) x))
    exact hzero _ _ (Or.inl ⟨(i, true), (j, true), x, rfl⟩)
  obtain ⟨T, hT⟩ := z353 g hc
  refine ⟨T, ?_⟩
  rintro ⟨j, b⟩ x
  cases b
  · change T ((z8 j)⁻¹) _ = _
    rw [map_inv, hT]
    exact hf (j, false) x
  · change T (z8 j) _ = _
    rw [hT]
    exact hf (j, true) x
def z142 {d r s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (L : ℕ)
    (π : z13 d s →ₗ[z1 d] M)
    (t : z55 r → Module.End (z1 d) (z13 d s)) : Prop :=
  Function.Surjective π ∧ (∀ i, z225 L (t i)) ∧
    ∀ i x, π (t i x) = T (z48 i) (π x)
def pLin {d s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (v : Fin s → M) : z13 d s →ₗ[z1 d] M where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]
theorem z677 {d r s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (v : Fin s → M) (h : z259 T v) :
    ∃ t, z142 T 1 (pLin (d := d) v) t := by
  classical
  have hstep (i : z55 r) : z48 i = z8 i.1 ∨ z48 i = (z8 i.1)⁻¹ := by
    unfold z48
    split <;> simp
  choose c hd he using fun (i : z55 r) j => h.2 i.1 _ (hstep i) j
  let t (i : z55 r) : Module.End (z1 d) (z13 d s) := pLin (c i)
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← h.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    simp [pLin, Pi.single_apply, ite_smul]
  · intro i k x hx j
    change ((∑ a, x a • c i a) j).totalDegree ≤ k + 1
    rw [Finset.sum_apply]
    apply z354
    intro a _
    exact (z222 _ _).trans (Nat.add_le_add (hx a) (hd i a j))
  · intro i x
    change pLin (d := d) v (∑ j, x j • c i j) = T (z48 i) (∑ j, x j • v j)
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul, he]
    rfl
theorem pKills {d s r L : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    {T : z2 r →* (M ≃ₗ[z1 d] M)} {π : z13 d s →ₗ[z1 d] M}
    {t : z55 r → Module.End (z1 d) (z13 d s)} (hp : z142 T L π t) :
    z84 pInv t ≤ LinearMap.ker π := by
  unfold z84
  apply sInf_le
  constructor
  · intro x hx
    rw [LinearMap.mem_ker]
    rcases hx with ⟨i, j, y, rfl⟩ | ⟨i, y, rfl⟩
    · rw [map_sub, hp.2.2, hp.2.2, hp.2.2, hp.2.2, sub_eq_zero]
      change (T (z48 i) * T (z48 j)) (π y) = (T (z48 j) * T (z48 i)) (π y)
      rw [← map_mul, ← map_mul, mul_comm]
    · rw [map_sub, hp.2.2, hp.2.2, sub_eq_zero]
      change (T (z48 i) * T (z48 (pInv i))) (π y) = π y
      rw [← map_mul, z658, mul_inv_cancel, map_one]
      rfl
  · intro i x hx
    rw [LinearMap.mem_ker, hp.2.2, LinearMap.mem_ker.mp hx, map_zero]
def pDiv {d s : ℕ} (q : z1 d) (J : Submodule (z1 d) (z13 d s)) :=
  J ⊔ LinearMap.range (q • (LinearMap.id : Module.End (z1 d) (z13 d s)))
theorem z535 {d s r : ℕ}
    (t : z55 r → Module.End (z1 d) (z13 d s)) (q : z1 d)
    (i) (x) (hx : x ∈ pDiv q (z84 pInv t)) : t i x ∈ pDiv q (z84 pInv t) := by
  obtain ⟨y, hy, z, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  change t i (y + q • w) ∈ _
  rw [map_add, map_smul]
  exact Submodule.mem_sup.mpr ⟨_, (z153 pInv t).2 i y hy, _, ⟨t i w, rfl⟩, rfl⟩
theorem pDesc {d s r : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (J : Submodule (z1 d) (z13 d s))
    (t : z55 r → Module.End (z1 d) (z13 d s))
    (U : z2 r →* ((z13 d s ⧸ J) ≃ₗ[z1 d] (z13 d s ⧸ J)))
    (hu : ∀ i x, U (z48 i) (J.mkQ x) = J.mkQ (t i x))
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (π : z13 d s →ₗ[z1 d] M)
    (hs : Function.Surjective π) (hk : J ≤ LinearMap.ker π)
    (he : ∀ i x, π (t i x) = T (z48 i) (π x)) :
    ∃ f : (z13 d s ⧸ J) →ₗ[z1 d] M,
      Function.Surjective f ∧ (∀ x, f (J.mkQ x) = π x) ∧ ∀ a x, f (U a x) = T a (f x) := by
  let f := J.liftQ π hk
  have hf (x) : f (J.mkQ x) = π x := rfl
  refine ⟨f, ?_, hf, pInter U T f ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨J.mkQ x, hf x⟩
  · intro j y
    obtain ⟨x, rfl⟩ := J.mkQ_surjective y
    change f (U (z48 (j, true)) (J.mkQ x)) = T (z48 (j, true)) (f (J.mkQ x))
    rw [hu, hf, hf, he]
def z257 {d r : ℕ} {X Y : Type} [AddCommGroup X] [Module (z1 d) X]
    [AddCommGroup Y] [Module (z1 d) Y]
    (U : z2 r →* (X ≃ₗ[z1 d] X)) (V : z2 r →* (Y ≃ₗ[z1 d] Y))
    (f : X →ₗ[z1 d] Y) : Prop :=
  ∀ a x, f (U a x) = V a (f x)
def z290 {d : ℕ} (X : Type) [AddCommGroup X] [Module (z1 d) X] : Prop :=
  ∀ c : z1 d, c ≠ 0 → ∀ x : X, c • x = 0 → x = 0
def pSplit {d r s L : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M))
    (t : z55 r → Module.End (z1 d) (z13 d s))
    (J N D : Submodule (z1 d) (z13 d s)) (q : z1 d)
    (U : z2 r →* ((z13 d s ⧸ J) ≃ₗ[z1 d] (z13 d s ⧸ J)))
    (V : z2 r →* ((z13 d s ⧸ N) ≃ₗ[z1 d] (z13 d s ⧸ N)))
    (W : z2 r →* ((z13 d s ⧸ D) ≃ₗ[z1 d] (z13 d s ⧸ D))) : Prop :=
  q ≠ 0 ∧ q.totalDegree ≤ s * ((s + 2) * L) ∧
  z290 (d := d) (z13 d s ⧸ N) ∧ (∀ x : z13 d s ⧸ D, q • x = 0) ∧
  z142 V L N.mkQ t ∧ z142 W L D.mkQ t ∧
  ∃ (f : (z13 d s ⧸ J) →ₗ[z1 d] M)
    (g : (z13 d s ⧸ J) →ₗ[z1 d] (z13 d s ⧸ N))
    (h : (z13 d s ⧸ J) →ₗ[z1 d] (z13 d s ⧸ D)),
    Function.Surjective f ∧ z257 U T f ∧ Function.Injective (g.prod h) ∧
    z257 U V g ∧ z257 U W h
theorem z561 {d s r L : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    {T : z2 r →* (M ≃ₗ[z1 d] M)} {π : z13 d s →ₗ[z1 d] M}
    {t : z55 r → Module.End (z1 d) (z13 d s)} (hp : z142 T L π t) :
    ∃ J N D q U V W, pSplit (L := L) T t J N D q U V W := by
  let J := z84 pInv t
  obtain ⟨N, q, hq, hd, hle, hk, hs, hn⟩ := z749 pInv t hp.2.1
  let D := pDiv q J
  have hJD : J ≤ D := le_sup_left
  have he : N ⊓ D = J := z435 J N q hq hle hk hs
  obtain ⟨U, hu⟩ := pQact t J le_rfl (z153 pInv t).2
  obtain ⟨V, hv⟩ := pQact t N hle hn
  obtain ⟨W, hw⟩ := pQact t D hJD (z535 t q)
  have hN (x) : N.mkQ x = 0 ↔ x ∈ N := Submodule.Quotient.mk_eq_zero N
  have hD (x) : D.mkQ x = 0 ↔ x ∈ D := Submodule.Quotient.mk_eq_zero D
  have ev (i x) : N.mkQ (t i x) = V (z48 i) (N.mkQ x) := (hv i x).symm
  have ew (i x) : D.mkQ (t i x) = W (z48 i) (D.mkQ x) := (hw i x).symm
  refine ⟨J, N, D, q, U, V, W, hq, hd, ?_, ?_,
    ⟨N.mkQ_surjective, hp.2.1, ev⟩, ⟨D.mkQ_surjective, hp.2.1, ew⟩, ?_⟩
  · intro c hc y hy
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    rw [← map_smul, hN] at hy
    exact (hN x).mpr (hs c hc x hy)
  · intro y
    obtain ⟨x, rfl⟩ := D.mkQ_surjective y
    rw [← map_smul, hD]
    exact (show LinearMap.range (q • (LinearMap.id : Module.End (z1 d) (z13 d s))) ≤ D
      from le_sup_right) (show q • x ∈ _ from ⟨x, rfl⟩)
  · obtain ⟨f, hf, _, ef⟩ := pDesc J t U hu T π hp.1 (pKills hp) hp.2.2
    obtain ⟨g, _, hg, eg⟩ := pDesc J t U hu V N.mkQ N.mkQ_surjective
      (fun x hx => LinearMap.mem_ker.mpr ((hN x).mpr (hle hx))) ev
    obtain ⟨h, _, hh, eh⟩ := pDesc J t U hu W D.mkQ D.mkQ_surjective
      (fun x hx => LinearMap.mem_ker.mpr ((hD x).mpr (hJD hx))) ew
    refine ⟨f, g, h, hf, ef, ?_, eg, eh⟩
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := J.mkQ_surjective y
    have hy' : (g (J.mkQ x), h (J.mkQ x)) = ((0, 0) : (z13 d s ⧸ N) × (z13 d s ⧸ D)) :=
      LinearMap.mem_ker.mp hy
    rw [hg, hh, Prod.mk.injEq, hN, hD] at hy'
    have hx : x ∈ N ⊓ D := hy'
    rw [he] at hx
    exact (Submodule.Quotient.mk_eq_zero J).mpr hx
abbrev z94 (m : ℕ) := MonoidAlgebra ℚ (z2 m)
abbrev z43 := AlgebraicClosure ℚ
abbrev z199 (m : ℕ) := z94 m →ₐ[ℚ] z43
def z69 {m : ℕ} : z2 m →* z94 m := MonoidAlgebra.of ℚ (z2 m)
def z39 {d r m : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (u : z2 m →* z2 r) :
    z94 m →ₐ[ℚ] Module.End ℚ M :=
  MonoidAlgebra.lift ℚ (Module.End ℚ M) (z2 m) {
    toFun := fun a => ((T (u a)).toLinearMap.restrictScalars ℚ)
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' := by intro a b; rw [map_mul, map_mul]; rfl }
theorem z111 {d r m : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (u : z2 m →* z2 r)
    (a : z2 m) (x : M) : z39 T u (z69 a) x = T (u a) x := by
  unfold z39 z69
  rw [MonoidAlgebra.lift_of]; rfl
def z331 {d r m : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (u : z2 m →* z2 r) (B : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (χ : ι → z199 m),
    (∀ i, Module.Finite ℚ (χ i).range) ∧
    (∑ i, Module.finrank ℚ (χ i).range) ≤ B ∧
    ∀ w, (∀ i, χ i w = 0) → z39 T u w = 0
def z162 {d r : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (B : ℕ) : Prop :=
  ∀ n (v : z2 n →* z2 r), ∃ (m : ℕ) (u : z2 m →* z2 n),
    Function.Injective u ∧ n ≤ m + B ∧ z331 T (v.comp u) B
set_option maxHeartbeats 900000 in
theorem z235 {d r m : ℕ} {X Y : Type}
    [AddCommGroup X] [Module ℚ X] [Module (z1 d) X] [IsScalarTower ℚ (z1 d) X]
    [AddCommGroup Y] [Module ℚ Y] [Module (z1 d) Y] [IsScalarTower ℚ (z1 d) Y]
    {U : z2 r →* (X ≃ₗ[z1 d] X)} {V : z2 r →* (Y ≃ₗ[z1 d] Y)}
    {f : X →ₗ[z1 d] Y} (hf : z257 U V f)
    (u : z2 m →* z2 r) (w : z94 m) (x : X) :
    f (z39 U u w x) = z39 V u w (f x) := by
  induction w using MonoidAlgebra.induction_on with
  | of a => rw [← show z69 a = MonoidAlgebra.of ℚ _ a from rfl, z111, z111, hf]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul c a ha =>
    change f.restrictScalars ℚ (z39 U u (c • a) x) =
      z39 V u (c • a) (f.restrictScalars ℚ x)
    simp only [map_smul, LinearMap.smul_apply]
    exact congrArg (c • ·) ha
def z333 {l m : ℕ} (u : z2 l →* z2 m) : z94 l →ₐ[ℚ] z94 m :=
  MonoidAlgebra.lift ℚ (z94 m) (z2 l) (z69.comp u)
theorem z554 {d r l m : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (v : z2 m →* z2 r)
    (u : z2 l →* z2 m) (w : z94 l) :
    z39 T (v.comp u) w = z39 T v (z333 u w) := by
  induction w using MonoidAlgebra.induction_on with
  | of a =>
    have hg : z333 u (z69 a) = z69 (u a) := by
      unfold z333 z69
      rw [MonoidAlgebra.lift_of]; rfl
    change z39 T _ (z69 a) = z39 T _ (z333 u (z69 a))
    rw [hg]
    apply LinearMap.ext
    intro x
    rw [z111, z111]; rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul c a ha => rw [map_smul, map_smul, map_smul, ha]
set_option maxHeartbeats 900000 in
theorem z456 {d r l m B : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    {T : z2 r →* (M ≃ₗ[z1 d] M)} {v : z2 m →* z2 r}
    (h : z331 T v B) (u : z2 l →* z2 m) :
    z331 T (v.comp u) B := by
  obtain ⟨ι, fi, χ, hf, hb, hr⟩ := h
  let ψ (i : ι) := (χ i).comp (z333 u)
  have hle (i) : (ψ i).range ≤ (χ i).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  let f (i) := (Subalgebra.inclusion (hle i)).toLinearMap
  have hi (i) : Function.Injective (f i) :=
    fun _ _ e => Subtype.ext (congrArg (fun z : (χ i).range => z.val) e)
  refine ⟨ι, fi, ψ, ?_, ?_, ?_⟩
  · intro i
    let _ := hf i
    exact Module.Finite.of_injective (f i) (hi i)
  · apply le_trans _ hb
    apply Finset.sum_le_sum
    intro i _
    let _ := hf i
    exact ((LinearEquiv.ofInjective (f i) (hi i)).finrank_eq).trans_le (Submodule.finrank_le _)
  · intro w hw
    rw [z554]
    exact hr _ hw
set_option maxHeartbeats 900000 in
theorem z648 {d r A B : ℕ} {X Y Z M : Type}
    [AddCommGroup X] [Module ℚ X] [Module (z1 d) X] [IsScalarTower ℚ (z1 d) X]
    [AddCommGroup Y] [Module ℚ Y] [Module (z1 d) Y] [IsScalarTower ℚ (z1 d) Y]
    [AddCommGroup Z] [Module ℚ Z] [Module (z1 d) Z] [IsScalarTower ℚ (z1 d) Z]
    [AddCommGroup M] [Module ℚ M] [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    {U : z2 r →* (X ≃ₗ[z1 d] X)} {V : z2 r →* (Y ≃ₗ[z1 d] Y)}
    {W : z2 r →* (Z ≃ₗ[z1 d] Z)} {T : z2 r →* (M ≃ₗ[z1 d] M)}
    {f : X →ₗ[z1 d] M} {g : X →ₗ[z1 d] Y} {h : X →ₗ[z1 d] Z}
    (hf : Function.Surjective f) (ef : z257 U T f) (hin : Function.Injective (g.prod h))
    (eg : z257 U V g) (eh : z257 U W h) (hv : z162 V A) (hw : z162 W B) :
    z162 T (A + B) := by
  intro n v
  obtain ⟨k, a, ha, hka, hma⟩ := hv n v
  obtain ⟨m, b, hb, hmb, hmb'⟩ := hw k (v.comp a)
  obtain ⟨ι, fi, χ, hχ, dχ, eχ⟩ := z456 hma b
  obtain ⟨κ, fk, ψ, hψ, dψ, eψ⟩ := hmb'
  let φ : ι ⊕ κ → z199 m := Sum.elim χ ψ
  refine ⟨m, a.comp b, ha.comp hb, by omega, ι ⊕ κ, inferInstance, φ, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact hχ i
    · exact hψ j
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add dχ dψ
  · intro w hw'
    have hx := eχ w (fun i => hw' (.inl i))
    have hy := eψ w (fun j => hw' (.inr j))
    let u := (v.comp a).comp b
    have hu (x : X) : z39 U u w x = 0 := by
      apply hin
      change (g (z39 U u w x), h (z39 U u w x)) = (g 0, h 0)
      rw [z235 eg, z235 eh]
      change z39 V u w = 0 at hx
      change z39 W u w = 0 at hy
      rw [hx, hy, map_zero, map_zero]; rfl
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hf y
    change z39 T u w (f x) = 0
    rw [← z235 ef, hu, map_zero]
def z369 (d s L B : ℕ) : Prop :=
  ∀ (r : ℕ) (Y : Type) [AddCommGroup Y] [Module ℚ Y]
    [Module (z1 d) Y] [IsScalarTower ℚ (z1 d) Y]
    (V : z2 r →* (Y ≃ₗ[z1 d] Y))
    (π : z13 d s →ₗ[z1 d] Y)
    (t : z55 r → Module.End (z1 d) (z13 d s)),
    z142 V L π t → z290 (d := d) Y → z162 V B
def z176 (d s L B : ℕ) : Prop :=
  ∀ (r : ℕ) (Z : Type) [AddCommGroup Z] [Module ℚ Z]
    [Module (z1 d) Z] [IsScalarTower ℚ (z1 d) Z]
    (W : z2 r →* (Z ≃ₗ[z1 d] Z))
    (π : z13 d s →ₗ[z1 d] Z)
    (t : z55 r → Module.End (z1 d) (z13 d s)),
    z142 W L π t → ∀ q : z1 d, q ≠ 0 → q.totalDegree ≤ s * ((s + 2) * L) →
    (∀ x : Z, q • x = 0) → z162 W B
set_option maxHeartbeats 900000 in
theorem z324 {d s r L A B : ℕ} {M : Type} [AddCommGroup M]
    [Module ℚ M] [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    {T : z2 r →* (M ≃ₗ[z1 d] M)} {π : z13 d s →ₗ[z1 d] M}
    {t : z55 r → Module.End (z1 d) (z13 d s)} (hp : z142 T L π t)
    (ha : z369 d s L A) (hb : z176 d s L B) : z162 T (A + B) := by
  obtain ⟨J, N, D, q, U, V, W, hq, hd, hy, hz, hv, hw, f, g, h, hf, ef, hi, eg, eh⟩ :=
    z561 hp
  exact z648 hf ef hi eg eh
    (ha r _ V N.mkQ t hv hy) (hb r _ W D.mkQ t hw q hq hd hz)
theorem pKeep {m : ℕ} {ι : Type} [Fintype ι] (χ : ι → z199 m)
    {M : Type} [AddCommGroup M] [Module ℚ M]
    (ρ : z94 m →ₐ[ℚ] Module.End ℚ M)
    (hr : ∀ w, (∀ i, χ i w = 0) → ρ w = 0) :
    ∃ S : Finset ι, (∀ w, (∀ i ∈ S, χ i w = 0) → ρ w = 0) ∧
      ∀ i ∈ S, ∃ w, ρ w ≠ 0 ∧ ∀ j ∈ S, j ≠ i → χ j w = 0 := by
  classical
  let X := Finset.univ.filter fun S : Finset ι =>
    ∀ w, (∀ i ∈ S, χ i w = 0) → ρ w = 0
  have hX : X.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun w h => hr w (fun i => h i (Finset.mem_univ _))⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image X Finset.card hX
  refine ⟨S, (Finset.mem_filter.mp hS).2, ?_⟩
  intro i hi
  by_contra! hn
  have ht : S.erase i ∈ X := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro w hw
    by_contra hne
    obtain ⟨j, hj, hn', hj'⟩ := hn w hne
    exact hj' (hw j (Finset.mem_erase.mpr ⟨hn', hj⟩))
  exact (not_lt_of_ge (hmin _ ht)) (Finset.card_erase_lt_of_mem hi)
theorem pImage {m : ℕ} (χ : z199 m) (hχ : Module.Finite ℚ χ.range) :
    ∃ (E : IntermediateField ℚ z43) (η : z94 m →ₐ[ℚ] E),
      Module.Finite ℚ E ∧ Module.finrank ℚ E = Module.finrank ℚ χ.range ∧
      Function.Surjective η ∧ ∀ w, (η w : z43) = χ w := by
  let E : IntermediateField ℚ z43 := {
    toSubalgebra := χ.range
    inv_mem' := by
      intro x hx
      by_cases he : x = 0
      · rw [he, inv_zero]
        exact χ.range.zero_mem
      let a : χ.range := ⟨x, hx⟩
      have ha : a ≠ 0 := fun h => he (congrArg Subtype.val h)
      let f : Module.End ℚ χ.range := LinearMap.mul ℚ χ.range a
      have hi : Function.Injective f := fun b c h => mul_left_cancel₀ ha h
      obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
      have hxb : x * (b : z43) = 1 := congrArg Subtype.val hb
      rw [show x⁻¹ = (b : z43) from inv_eq_of_mul_eq_one_right hxb]
      exact b.property }
  exact ⟨E, χ.rangeRestrict, hχ, rfl, χ.rangeRestrict_surjective, fun _ => rfl⟩
def pChar {m : ℕ} {E : Type} [Field E] [Algebra ℚ E] (η : z94 m →ₐ[ℚ] E) :
    z2 m →* Eˣ where
  toFun a := ⟨η (z69 a), η (z69 a⁻¹),
    by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
    by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩
  map_one' := by
    apply Units.ext
    change η (z69 1) = 1
    rw [map_one, map_one]
  map_mul' a b := by
    apply Units.ext
    change η (z69 (a * b)) = η (z69 a) * η (z69 b)
    rw [map_mul, map_mul]
theorem pCopy {m : ℕ} {M E : Type} [AddCommGroup M] [Module ℚ M]
    [Field E] [Algebra ℚ E]
    (ρ : z94 m →ₐ[ℚ] Module.End ℚ M) (η : z94 m →ₐ[ℚ] E)
    (hs : Function.Surjective η) (y : M) (hy : y ≠ 0)
    (hz : ∀ w, η w = 0 → ρ w y = 0) :
    ∃ j : E →ₗ[ℚ] M, Function.Injective j ∧ ∀ w x, ρ w (j x) = j (η w * x) := by
  choose t ht using hs
  have he (u v) (h : η u = η v) : ρ u y = ρ v y := by
    have h' := hz (u - v) (by rw [map_sub, h, sub_self])
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h'
  let j : E →ₗ[ℚ] M := {
    toFun x := ρ (t x) y
    map_add' x z := by
      rw [he (t (x + z)) (t x + t z) (by rw [ht, map_add, ht, ht]), map_add,
        LinearMap.add_apply]
    map_smul' c x := by
      rw [he (t (c • x)) (c • t x) (by rw [ht, map_smul, ht]), map_smul,
        LinearMap.smul_apply]
      rfl }
  have hj (w x) : ρ w (j x) = j (η w * x) := by
    change (ρ w * ρ (t x)) y = ρ (t (η w * x)) y
    rw [← map_mul]
    exact he _ _ (by rw [map_mul, ht, ht])
  have h1 : j 1 = y := by
    change ρ (t 1) y = _
    rw [he _ 1 (by rw [ht, map_one]), map_one]
    rfl
  refine ⟨j, ?_, hj⟩
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra hn
  apply hy
  have h := hj (t x⁻¹) x
  rw [ht, inv_mul_cancel₀ hn, h1, LinearMap.mem_ker.mp hx, map_zero] at h
  exact h.symm
set_option maxHeartbeats 900000 in
theorem z750 {d r m B : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (u : z2 m →* z2 r)
    (h : z331 T u B) : z232 T u B := by
  classical
  obtain ⟨ι, fi, χ, hf, hb, hr⟩ := h
  let ρ := z39 T u
  obtain ⟨S, hS, hw⟩ := pKeep χ ρ hr
  let e := (Fintype.equivFin ↥S).symm
  let f (i : Fin (Fintype.card ↥S)) := (e i).val
  choose E η hfin hdim hsur hval using fun i => pImage (χ (f i)) (hf _)
  refine ⟨Fintype.card ↥S, E, hfin, ?_, (fun i => pChar (η i)), ?_, ?_⟩
  · simp only [hdim]
    calc
      _ = ∑ j : ↥S, Module.finrank ℚ (χ j.val).range :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ j ∈ S, Module.finrank ℚ (χ j).range :=
        Finset.sum_attach S (fun j => Module.finrank ℚ (χ j).range)
      _ ≤ ∑ j, Module.finrank ℚ (χ j).range :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ B := hb
  · intro i
    obtain ⟨w, hn, hzero⟩ := hw (f i) (e i).property
    have hex : ∃ x, ρ w x ≠ 0 := by
      by_contra! h'
      exact hn (LinearMap.ext h')
    obtain ⟨x, hx⟩ := hex
    have hz (z) (he : η i z = 0) : ρ z (ρ w x) = 0 := by
      change (ρ z * ρ w) x = _
      rw [← map_mul]
      have hzw : ρ (z * w) = 0 := by
        apply hS
        intro j hj
        rw [map_mul]
        by_cases he' : j = f i
        · rw [he', ← hval, he]
          simp
        · rw [hzero j hj he', mul_zero]
      rw [hzw]
      rfl
    obtain ⟨j, hj, he⟩ := pCopy ρ (η i) (hsur i) _ hx hz
    refine ⟨j, hj, ?_⟩
    intro a y
    rw [← z111 T u]
    exact he (z69 a) y
  · intro a ha
    have hz : ρ (z69 a - 1) = 0 := by
      apply hS
      intro j hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      have hj' : f i = j := congrArg Subtype.val hi
      have hh : η i (z69 a) = 1 :=
        congrArg (fun z : (E i)ˣ => (z : E i)) (ha i)
      rw [← hj', map_sub, map_one, ← hval, hh]
      simp
    rw [map_sub, map_one, sub_eq_zero] at hz
    apply LinearEquiv.ext
    intro x
    rw [← z111 T u]
    exact congrArg (fun z : Module.End ℚ M => z x) hz
def z90 {d s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (v : Fin s → M) (k : ℕ) (x : M) : Prop :=
  ∃ c : z13 d s, z77 k c ∧ pLin v c = x
theorem z483 {d s L : ℕ} (c : Fin s → z13 d s)
    (hc : ∀ j, z77 L (c j)) : z225 L (pLin c) := by
  intro k x hx i
  change ((∑ j, x j • c j) i).totalDegree ≤ k + L
  rw [Finset.sum_apply]
  apply z354
  intro j _
  exact (z222 _ _).trans (Nat.add_le_add (hx j) (hc j i))
theorem z595 {d r s L : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (v : Fin s → M)
    (hv : ∀ x, ∃ k, z90 (d := d) v k x)
    (ht : ∀ i j, z90 (d := d) v L (T (z48 i) (v j))) :
    ∃ t, z142 T L (pLin (d := d) v) t := by
  choose c hd he using ht
  refine ⟨fun i => pLin (c i), ?_, fun i => z483 _ (hd i), ?_⟩
  · intro x
    obtain ⟨k, a, _, ha⟩ := hv x
    exact ⟨a, ha⟩
  · intro i x
    change pLin (d := d) v (∑ j, x j • c i j) = T (z48 i) (∑ j, x j • v j)
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul, he]
theorem pStart {d s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (v : Fin s → M) (i : Fin s) : z90 (d := d) v 0 (v i) := by
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro j
    simp only [Pi.single_apply]
    split <;> simp
  · simp [pLin, Pi.single_apply, ite_smul]
theorem pStep {d s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    {v : Fin s → M} {k n : ℕ} {x : M} (a : z1 d) (ha : a.totalDegree ≤ n)
    (h : z90 (d := d) v k x) : z90 (d := d) v (n + k) (a • x) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨a • c, fun i => (z222 _ _).trans
    (Nat.add_le_add ha (hc i)), map_smul _ _ _⟩
def z202 {d : ℕ} (a : Fin (d+1) → ℚ) (z : z1 (d+1)) :
    z1 d →ₐ[ℚ] z1 (d+1) :=
  MvPolynomial.aeval (fun i : Fin d =>
    MvPolynomial.X i.succ - MvPolynomial.C (a i.succ) * z)
theorem z374 {d : ℕ} (m : Fin (d+1) →₀ ℕ) (hm : m ≠ 0) :
    ∃ i n, m = Finsupp.single i 1 + n := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single i 1 ≤ m := by
    intro j
    by_cases h : i = j
    · subst j
      simp only [Finsupp.single_eq_same]
      omega
    · simp [Ne.symm h]
  exact ⟨i, m - Finsupp.single i 1, (add_tsub_cancel_of_le hle).symm⟩
theorem z560 {d : ℕ} (q : z1 (d+1)) (hq : q ≠ 0) :
    ∃ (a : Fin (d+1) → ℚ) (z : z1 (d+1)),
      MvPolynomial.X 0 = MvPolynomial.C (a 0) * z ∧
      MvPolynomial.eval a (MvPolynomial.homogeneousComponent q.totalDegree q) ≠ 0 := by
  classical
  let p := MvPolynomial.homogeneousComponent q.totalDegree q
  have hp : p ≠ 0 := by
    obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup q.support
      (MvPolynomial.support_nonempty.mpr hq) Finsupp.degree
    have hdeg : m.degree = q.totalDegree := he.symm
    intro h
    have hm' := congrArg (MvPolynomial.coeff m) h
    rw [show p = MvPolynomial.homogeneousComponent q.totalDegree q from rfl,
      MvPolynomial.coeff_homogeneousComponent, if_pos hdeg] at hm'
    exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hm')
  have hex : ∃ a, MvPolynomial.eval a (MvPolynomial.X 0 * p) ≠ 0 := by
    by_contra! h
    have h' : MvPolynomial.X 0 * p = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [h, map_zero]
    exact (mul_ne_zero (MvPolynomial.X_ne_zero _) hp) h'
  obtain ⟨a, ha⟩ := hex
  rw [map_mul, MvPolynomial.eval_X] at ha
  obtain ⟨h0, hp'⟩ := mul_ne_zero_iff.mp ha
  refine ⟨a, MvPolynomial.C (a 0)⁻¹ * MvPolynomial.X 0, ?_, hp'⟩
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul]
theorem z348 {d s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    (π : z13 d s →ₗ[z1 d] M) (b : z13 d s) :
    π b = ∑ i, b i • π (Pi.single i 1) := by
  have h : b = ∑ i, b i • (Pi.single i 1 : z13 d s) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    π b = π (∑ i, b i • (Pi.single i 1 : z13 d s)) := congrArg π h
    _ = _ := by simp [map_sum]
def z445 (d s L B : ℕ) : Prop :=
  ∀ (r : ℕ) (M : Type) [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M))
    (π : z13 d s →ₗ[z1 d] M)
    (t : z55 r → Module.End (z1 d) (z13 d s)), z142 T L π t → z162 T B
theorem z203 {d r A B : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    {T : z2 r →* (M ≃ₗ[z1 d] M)} (h : z162 T A) (hle : A ≤ B) : z162 T B := by
  intro n v
  obtain ⟨m, u, hi, hr, ι, fi, χ, hf, hb, he⟩ := h n v
  exact ⟨m, u, hi, hr.trans (Nat.add_le_add_left hle _), ι, fi, χ, hf, hb.trans hle, he⟩
theorem z569 (s L k : ℕ) (h : k ≤ s * ((s+2)*L)) :
    s*(k+1) + (k+L) + 2 ≤ 5 * (s+L+2)^4 := by
  let n := s+L+2
  have hs : s ≤ n := by unfold n; omega
  have hl : L ≤ n := by unfold n; omega
  have hk : k ≤ n^3 :=
    h.trans ((Nat.mul_le_mul hs (Nat.mul_le_mul (show s+2 ≤ n by unfold n; omega) hl)).trans
      (by ring_nf; exact le_rfl))
  calc
    _ ≤ n*(n^3+1) + (n^3+n) + 2 :=
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul hs (Nat.add_le_add_right hk 1)) (Nat.add_le_add hk hl)) 2
    _ ≤ 5 * n^4 := by
      unfold n
      ring_nf
      omega
def z311 : Prop :=
  ∀ d : ℕ, ∃ C e : ℕ, ∀ s L : ℕ, z369 d s L (C * (s+L+2)^e)
def z269 {n : ℕ} {F : Type} [AddCommGroup F] [Module ℚ F] (z : Fin n → F) :
    (Fin n → ℚ) →ₗ[ℚ] F where
  toFun x := ∑ i, x i • z i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]
def z498 {r n : ℕ} (v : z2 n →* z2 r) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  z269 (fun i j => ((v (z8 i)).toAdd j : ℚ))
def pKern {r : ℕ} {B : Type} [CommRing B] [Algebra ℚ B]
    (b c : Fin r → B) (ν : Fin r → ℤ) (h : ℕ) : Prop :=
  ∀ (R : Type) [AddCommGroup R] [Module ℚ R] (f : B →ₗ[ℚ] B →ₗ[ℚ] R),
    ∀ k ≤ h, (∑ i, ν i • f ((b i)^k) ((c i)^k)) = 0
theorem z294 {r : ℕ} {E : Type} [AddCommGroup E]
    (f : z2 r →* Multiplicative E) (a : z2 r) :
    (f a).toAdd = ∑ i, a.toAdd i • (f (z8 i)).toAdd := by
  revert a
  refine pAll (fun a => (f a).toAdd = ∑ i, a.toAdd i • (f (z8 i)).toAdd) ?_ ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [map_mul, toAdd_mul, ha, hb, ← Finset.sum_add_distrib]
    simp [add_smul]
  · intro a ha
    rw [map_inv, toAdd_inv, ha]
    simp
  · intro j
    simp [z8, ite_smul]
theorem z680 {r h : ℕ} {R : Type} [CommRing R] (ν : Fin r → ℤ)
    (a : Fin r → R) (hν : ∀ k ≤ h, ∑ i, ν i • (1 + a i)^k = 0) :
    ∀ j ≤ h, ∑ i, ν i • (a i)^j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he := hν j hj
    have hu (i) : (1 + a i)^j = ∑ k ∈ Finset.range (j+1), (a i)^k * j.choose k := by
      rw [add_comm, add_pow]
      simp
    simp only [hu, Finset.smul_sum] at he
    rw [Finset.sum_comm, Finset.sum_range_succ] at he
    have hz : ∑ k ∈ Finset.range j, ∑ i, ν i • (a i ^ k * (j.choose k : R)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [← smul_mul_assoc, ← Finset.sum_mul, ih k hk (hk.le.trans hj), zero_mul]
    rw [hz, zero_add] at he
    simpa using he
theorem z610 {r : ℕ} {R : Type} [Group R] (f g : z2 r →* R)
    (he : ∀ i, f (z8 i) = g (z8 i)) : ∀ a, f a = g a := by
  refine pAll _ (by simp) ?_ ?_ he
  · intro a b ha hb
    rw [map_mul, map_mul, ha, hb]
  · intro a ha
    rw [map_inv, map_inv, ha]
def z59 {r : ℕ} {B : Type} [CommRing B] (b : z2 r →* Bˣ)
    (i : Fin r) : B := (b (z8 i) : Bˣ)
def z130 {r : ℕ} {B : Type} [CommRing B] (b : z2 r →* Bˣ)
    (i : Fin r) : B := ((b (z8 i))⁻¹ : Bˣ)
def z83 {r m : ℕ} {B : Type} [CommRing B] [Algebra ℚ B]
    (b : z2 r →* Bˣ) (u : z2 m →* z2 r) : z94 m →ₐ[ℚ] B :=
  MonoidAlgebra.lift ℚ B (z2 m) ((Units.coeHom B).comp (b.comp u))
theorem z198 {r m : ℕ} {B : Type} [CommRing B] [Algebra ℚ B]
    (b : z2 r →* Bˣ) (u : z2 m →* z2 r) (a) :
    z83 b u (z69 a) = ↑(b (u a)) := by
  unfold z83 z69
  rw [MonoidAlgebra.lift_of]; rfl
theorem z550 {m : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (f g : z94 m →ₐ[ℚ] R) (h : ∀ a, f (z69 a) = g (z69 a)) :
    ∀ w, f w = g w := by
  intro w
  induction w using MonoidAlgebra.induction_on with
  | of a => exact h a
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul c a ha => rw [map_smul, map_smul, ha]
theorem z584 {d s : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    {v : Fin s → M} {k l : ℕ} {x : M} (h : z90 (d := d) v k x) (e : k ≤ l) :
    z90 (d := d) v l x := by
  obtain ⟨c,hc,hx⟩ := h
  exact ⟨c, fun j => (hc j).trans e, hx⟩
theorem z513 {d s k : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    {v : Fin s → M} {ι : Type} (S : Finset ι) (x : ι → M)
    (hx : ∀ i ∈ S, z90 (d := d) v k (x i)) :
    z90 (d := d) v k (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0, by intro j; simp, map_zero _⟩
  | @insert a s ha ih =>
    obtain ⟨b,hb,eb⟩ := hx a (Finset.mem_insert_self _ _)
    obtain ⟨c,hc,ec⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    refine ⟨b+c, fun i => (MvPolynomial.totalDegree_add _ _).trans (max_le (hb i) (hc i)), ?_⟩
    rw [map_add, eb, ec, Finset.sum_insert ha]
theorem z721 {d s k : ℕ} {M : Type} [AddCommGroup M] [Module (z1 d) M]
    {v : Fin s → M} {x y : M} (hx : z90 (d := d) v k x) (hy : z90 (d := d) v k y) :
    z90 (d := d) v k (x-y) := by
  obtain ⟨b,hb,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  exact ⟨b-c, fun i => (MvPolynomial.totalDegree_sub _ _).trans (max_le (hb i) (hc i)),
    map_sub _ _ _⟩
def pVar {d : ℕ} (a : Fin (d+1) → ℚ) (z : z1 (d+1)) (i : Fin (d+1)) :=
  (MvPolynomial.X i : z1 (d+1)) - MvPolynomial.C (a i) * z
structure z323 {d : ℕ} (a : Fin (d+1) → ℚ) (z : z1 (d+1))
    (F : ℕ → z1 (d+1) → Prop) : Prop where
  up : ∀ {k l x}, F k x → k ≤ l → F l x
  sub : ∀ {k x y}, F k x → F k y → F k (x-y)
  sum : ∀ {k} (I : Finset (Fin (d+1) →₀ ℕ)) (f : (Fin (d+1) →₀ ℕ) → z1 (d+1)),
    (∀ i ∈ I, F k (f i)) → F k (∑ i ∈ I, f i)
  rat : ∀ {k x} (c : ℚ), F k x → F k ((MvPolynomial.C c : z1 (d+1)) * x)
  var : ∀ {k x} (i), F k x → F (k+1) (pVar a z i * x)
theorem pFadd {d : ℕ} {a : Fin (d+1) → ℚ} {z : z1 (d+1)}
    {F : ℕ → z1 (d+1) → Prop} (h : z323 a z F)
    {k x y} (hx : F k x) (hy : F k y) : F k (x+y) := by
  simpa using h.sub hx (h.sub (h.sub hy hy) hy)
abbrev pMon {d : ℕ} (m : Fin (d+1) →₀ ℕ) (c : ℚ) : z1 (d+1) :=
  MvPolynomial.monomial m c
def z427 {d : ℕ} (z : z1 (d+1)) (F : ℕ → z1 (d+1) → Prop)
    (k : ℕ) : Prop :=
  ∀ (m : Fin (d+1) →₀ ℕ) (c : ℚ) (t : ℕ), m.degree + t = k →
    F k (pMon m c * z^t)
set_option maxHeartbeats 900000 in
theorem z373 {d : ℕ} {a : Fin (d+1) → ℚ} {z : z1 (d+1)}
    {F : ℕ → z1 (d+1) → Prop} (h : z323 a z F) (k : ℕ)
    (ih : ∀ l < k, z427 z F l) (m : Fin (d+1) →₀ ℕ) (c : ℚ) (t : ℕ)
    (he : m.degree + t = k) :
    F k (pMon m c * z^t - MvPolynomial.C (MvPolynomial.eval a (pMon m c)) * z^k) := by
  classical
  generalize hn : m.degree = n
  induction n generalizing m t with
  | zero =>
    have hm : m = 0 := by
      by_contra hm
      obtain ⟨i,b,rfl⟩ := z374 m hm
      rw [map_add, Finsupp.degree_single] at hn
      omega
    subst m
    have ht : t = k := by simpa using he
    subst t
    have hz : F k 0 := by
      simpa using h.sum (k := k) ∅ (fun _ => 0) (by simp)
    change F k (MvPolynomial.C c * z^k - MvPolynomial.C (MvPolynomial.eval a (MvPolynomial.C c)) * z^k)
    rwa [MvPolynomial.eval_C, sub_self]
  | succ n ind =>
    have hm : m ≠ 0 := by intro e; simp [e] at hn
    obtain ⟨i,b,rfl⟩ := z374 m hm
    rw [map_add, Finsupp.degree_single] at hn he
    have hb : b.degree = n := by omega
    have hu := ih (b.degree+t) (by omega) b c t rfl
    have hu' := h.var i hu
    rw [show b.degree + t + 1 = k by omega] at hu'
    have hv := h.rat (a i) (ind b (t+1) (by omega) hb)
    have em : pMon (Finsupp.single i 1 + b) c = MvPolynomial.X i * pMon b c := by
      unfold pMon
      rw [add_comm (Finsupp.single i 1) b,MvPolynomial.monomial_add_single,pow_one,
        mul_comm (MvPolynomial.X i : z1 (d+1))]
    rw [em, map_mul, MvPolynomial.eval_X, map_mul]
    convert pFadd h hu' hv using 1
    unfold pVar
    rw [pow_succ z t]
    ring
theorem z412 {d : ℕ} (q : z1 (d+1)) :
    (∑ m ∈ q.support, pMon m (MvPolynomial.coeff m q)) = q := by
  exact (MvPolynomial.as_sum q).symm
theorem z737 {d : ℕ} (q : z1 (d+1)) (k : ℕ) :
    (∑ m ∈ q.support, if m.degree = k then pMon m (MvPolynomial.coeff m q) else 0) =
      MvPolynomial.homogeneousComponent k q := by
  classical
  ext n
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_homogeneousComponent]
  by_cases hn : n ∈ q.support
  · rw [Finset.sum_eq_single_of_mem n hn]
    · split <;> simp [pMon]
    · intro b hb hbn
      split <;> simp [pMon, MvPolynomial.coeff_monomial, hbn]
  · rw [Finset.sum_eq_zero]
    · have h0 : MvPolynomial.coeff n q = 0 := by
        by_contra hne
        exact hn (MvPolynomial.mem_support_iff.mpr hne)
      simp [h0]
    · intro b hb
      have hbn : b ≠ n := by rintro rfl; contradiction
      split <;> simp [pMon, MvPolynomial.coeff_monomial, hbn]
set_option maxHeartbeats 900000 in
theorem z591 {d : ℕ} {a : Fin (d+1) → ℚ} {z : z1 (d+1)}
    {F : ℕ → z1 (d+1) → Prop} (h : z323 a z F) (q : z1 (d+1))
    (hd : MvPolynomial.eval a (MvPolynomial.homogeneousComponent q.totalDegree q) ≠ 0)
    (hq : ∀ k t : ℕ, F k (q * z^t)) (hz : ∀ k ≤ q.totalDegree, F k (z^k)) :
    ∀ k, z427 z F k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hk : F k (z^k) := by
      by_cases e : k ≤ q.totalDegree
      · exact hz k e
      let t := k-q.totalDegree
      let mterm := fun m => pMon m (MvPolynomial.coeff m q)
      let lead := fun (m : Fin (d+1) →₀ ℕ) => if m.degree = q.totalDegree then mterm m else 0
      have hm (m) (hmem : m ∈ q.support) :
          F k (mterm m * z^t - MvPolynomial.C (MvPolynomial.eval a (lead m)) * z^k) := by
        have hle : m.degree ≤ q.totalDegree := Finset.le_sup hmem (f := Finsupp.degree)
        by_cases he : m.degree = q.totalDegree
        · simp only [lead, if_pos he]
          exact z373 h k ih m _ _ (by unfold t; omega)
        · have lt : m.degree+t < k := by unfold t; omega
          simpa [lead, he, mterm] using h.up (ih _ lt m (MvPolynomial.coeff m q) t rfl) lt.le
      have hs := h.sum q.support _ hm
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← map_sum, ← map_sum, show (∑ m ∈ q.support, mterm m) = q from z412 q,
        show (∑ m ∈ q.support, lead m) = MvPolynomial.homogeneousComponent q.totalDegree q
          from z737 q _] at hs
      have hx := h.rat (MvPolynomial.eval a
        (MvPolynomial.homogeneousComponent q.totalDegree q))⁻¹ (h.sub (hq k t) hs)
      rwa [sub_sub_cancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul] at hx
    intro m c t he
    simpa using pFadd h (z373 h k ih m c t he)
      (h.rat (MvPolynomial.eval a (pMon m c)) hk)
theorem z587 {d : ℕ} {a : Fin (d+1) → ℚ} {z : z1 (d+1)}
    {F : ℕ → z1 (d+1) → Prop} (h : z323 a z F)
    (ha : ∀ k, z427 z F k) (q : z1 (d+1)) (t L : ℕ)
    (hle : q.totalDegree + t ≤ L) : F L (q * z^t) := by
  have hs := h.sum (k := L) q.support (fun m => pMon m (MvPolynomial.coeff m q) * z^t)
    (fun m hm => h.up (ha _ m _ _ rfl) (Nat.add_le_add_right
      (show m.degree ≤ q.totalDegree from Finset.le_sup hm (f := Finsupp.degree)) _ |>.trans hle))
  rwa [← Finset.sum_mul, z412] at hs
theorem z557 {d s : ℕ} {M : Type} [AddCommGroup M]
    [Module (z1 (d+1)) M] [Module (z1 d) M]
    (a : Fin (d+1) → ℚ) (z : z1 (d+1))
    (h0 : MvPolynomial.X 0 = MvPolynomial.C (a 0) * z)
    (hr : ∀ (b : z1 d) (x : M), b • x = z202 a z b • x)
    (v : Fin s → M) (y : M) :
    z323 a z (fun k p => z90 (d := d) v k (p • y)) := by
  constructor
  · exact fun h e => z584 h e
  · intro k x w hx hw
    rw [sub_smul]
    exact z721 hx hw
  · intro k I f h
    rw [Finset.sum_smul]
    exact z513 I _ h
  · intro k x c hx
    rw [mul_smul]
    have hc : z202 a z (MvPolynomial.C c) = MvPolynomial.C c :=
      (z202 a z).commutes c
    rw [← hc, ← hr]
    simpa using pStep (MvPolynomial.C c : z1 d) (n := 0) (by simp) hx
  · intro k x i hx
    rw [mul_smul]
    cases i using Fin.cases with
    | zero =>
      simp only [pVar, h0, sub_self, zero_smul]
      exact ⟨0, by intro j; simp, map_zero _⟩
    | succ j =>
      have hj : z202 a z (MvPolynomial.X j) = pVar a z j.succ := by
        simp [z202, pVar]
      rw [← hj, ← hr, add_comm k]
      exact pStep _ (by simp) hx
theorem z581 {d l r B : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    [Module (z1 l) M] [IsScalarTower ℚ (z1 l) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (U : z2 r →* (M ≃ₗ[z1 l] M))
    (he : ∀ a x, U a x = T a x) (hu : z162 U B) : z162 T B := by
  intro n v
  obtain ⟨m,u,hi,hn,ι,fi,χ,hf,hb,hw⟩ := hu n v
  refine ⟨m,u,hi,hn,ι,fi,χ,hf,hb,?_⟩
  intro w h
  have heq : ∀ w, z39 T (v.comp u) w = z39 U (v.comp u) w := by
    intro z
    induction z using MonoidAlgebra.induction_on with
    | of a =>
      apply LinearMap.ext
      intro x
      change z39 T (v.comp u) (z69 a) x = z39 U (v.comp u) (z69 a) x
      rw [z111,z111,he]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | smul c a ha => rw [map_smul,map_smul,ha]
  rw [heq]
  exact hw w h
theorem z448 {d l r : ℕ} {M : Type} [AddCommGroup M]
    [Module (z1 d) M] [Module (z1 l) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M))
    (g : z1 l →ₐ[ℚ] z1 d)
    (hr : ∀ (b : z1 l) (x : M), b • x = g b • x) :
    ∃ U : z2 r →* (M ≃ₗ[z1 l] M), ∀ a x, U a x = T a x := by
  let f (a : z2 r) : M ≃ₗ[z1 l] M := {
    toFun := T a
    invFun := (T a).symm
    left_inv := (T a).left_inv
    right_inv := (T a).right_inv
    map_add' := map_add (T a)
    map_smul' := by
      intro b x
      change T a (b • x) = b • T a x
      rw [hr, hr, map_smul] }
  refine ⟨{ toFun := f, map_mul' := ?_, map_one' := ?_ }, fun _ _ => rfl⟩
  · apply LinearEquiv.ext
    intro x
    change T 1 x = x
    rw [map_one]
    rfl
  · intro a b
    apply LinearEquiv.ext
    intro x
    change T (a*b) x = T a (T b x)
    rw [map_mul]
    rfl
set_option maxHeartbeats 1800000 in
theorem pLower {d s L B : ℕ}
    (ih : ∀ k ≤ s*((s+2)*L), z445 d (s*(k+1)) (k+L) B) :
    z176 (d+1) s L B := by
  classical
  intro r M _ _ _ _ T π t hp q hq hb hkill
  obtain ⟨a,z,h0,ha⟩ := z560 q hq
  let _ : Module (z1 d) M := Module.compHom M (z202 a z).toRingHom
  have hr (b : z1 d) (x : M) : b • x = (z202 a z b) • x := rfl
  let _ : IsScalarTower ℚ (z1 d) M := by
    constructor
    intro c b x
    rw [hr, hr, map_smul, smul_assoc]
  obtain ⟨U,hu⟩ := z448 T (z202 a z) hr
  let k := q.totalDegree
  let e : Fin (s*(k+1)) ≃ Fin s × Fin (k+1) := finProdFinEquiv.symm
  let y (j : Fin s) := π (Pi.single j 1)
  let v (i : Fin (s*(k+1))) := z^((e i).2.val) • y (e i).1
  have hd (i : Fin s) (p : z1 (d+1)) (l D : ℕ) (he : p.totalDegree + l ≤ D) :
      z90 (d := d) v D ((p * z^l) • y i) := by
    have hf := z557 a z h0 hr v (y i)
    apply z587 hf _ p l D he
    apply z591 hf q ha
    · intro n u
      rw [mul_smul,hkill]
      exact ⟨0, by intro j; simp, map_zero _⟩
    · intro n hn
      let j := e.symm (i, ⟨n, Nat.lt_succ_of_le hn⟩)
      have hj : v j = z^n • y i := by simp [v,j]
      rw [← hj]
      exact z584 (pStart v j) (Nat.zero_le _)
  have he (x : z13 (d+1) s) (l D : ℕ) (hx : ∀ i, (x i).totalDegree + l ≤ D) :
      z90 (d := d) v D (z^l • π x) := by
    rw [z348, Finset.smul_sum]
    apply z513
    intro i _
    rw [← mul_smul, mul_comm (z^l) (x i)]
    exact hd i _ _ _ (hx i)
  have hv : ∀ x, ∃ D, z90 (d := d) v D x := by
    intro x
    obtain ⟨b,rfl⟩ := hp.1 x
    refine ⟨Finset.univ.sup (fun i => (b i).totalDegree), ?_⟩
    simpa using he b 0 (Finset.univ.sup (fun i => (b i).totalDegree))
      (by
        intro i
        rw [add_zero]
        exact Finset.le_sup (f := fun j => (b j).totalDegree) (Finset.mem_univ i))
  have ht : ∀ i j, z90 (d := d) v (k+L) (U (z48 i) (v j)) := by
    intro i j
    rw [hu]
    unfold v y
    rw [map_smul, ← hp.2.2]
    apply he
    intro b
    have ht := hp.2.1 i 0 (Pi.single (e j).1 1) (by
      intro c
      simp only [Pi.single_apply]
      split <;> simp) b
    have hj := (e j).2.isLt
    omega
  obtain ⟨t',hp'⟩ := z595 U v hv ht
  exact z581 T U hu (ih k hb r M U _ t' hp')
theorem z641 (s L B : ℕ) : z176 0 s L B := by
  intro r M _ _ _ _ T π t hp q hq hb hz n v
  let a : Fin 0 → ℚ := Fin.elim0
  have e : q = MvPolynomial.C (MvPolynomial.eval a q) := by
    apply MvPolynomial.funext
    intro b
    rw [MvPolynomial.eval_C, show b = a from Subsingleton.elim _ _]
  have h : MvPolynomial.eval a q ≠ 0 := by
    intro he
    apply hq
    rw [e, he, map_zero]
  have hM (x : M) : x = 0 := by
    have hu := congrArg (fun y : M =>
      (MvPolynomial.C ((MvPolynomial.eval a q)⁻¹) : z1 0) • y) (hz x)
    change (MvPolynomial.C ((MvPolynomial.eval a q)⁻¹) : z1 0) • (q • x) = _ at hu
    rw [← mul_smul, show (MvPolynomial.C ((MvPolynomial.eval a q)⁻¹) : z1 0) * q = 1
      by
         conv_lhs => rhs; rw [e]
         rw [← map_mul, inv_mul_cancel₀ h, map_one]] at hu
    simpa using hu
  refine ⟨n, MonoidHom.id _, fun _ _ h => h, Nat.le_add_right _ _, Empty, inferInstance,
    Empty.elim, fun i => Empty.elim i, by simp, ?_⟩
  intro w _
  exact LinearMap.ext fun x => hM _
theorem z488 (hf : z311) :
    ∀ d, ∃ C e : ℕ, ∀ s L, z445 d s L (C*(s+L+2)^e) := by
  intro d
  induction d with
  | zero =>
    obtain ⟨C,e,he⟩ := hf 0
    refine ⟨C,e,?_⟩
    intro s L r M _ _ _ _ T π t hp
    exact z203 (z324 hp (he s L) (z641 s L 0)) (by simp)
  | succ d ind =>
    obtain ⟨A,f,hf'⟩ := hf (d+1)
    obtain ⟨C,e,he⟩ := ind
    refine ⟨A+C*5^e, max f (4*e), ?_⟩
    intro s L r M _ _ _ _ T π t hp
    let B := C*5^e*(s+L+2)^(4*e)
    have hu : z176 (d+1) s L B := by
      apply pLower
      intro k hk r M _ _ _ _ U π t hp
      apply z203 (he (s*(k+1)) (k+L) r M U π t hp)
      have h := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (z569 s L k hk) e)
      rwa [mul_pow, ← pow_mul, ← mul_assoc] at h
    apply z203 (z324 hp (hf' s L) hu)
    rw [add_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
theorem pOfTF (hf : z311) : z123 := by
  intro d
  obtain ⟨C,e,he⟩ := z488 hf d
  refine ⟨C*3^e,e,?_⟩
  intro s r M _ _ _ _ T v hv
  obtain ⟨t,ht⟩ := z677 T v hv
  have hb : C*(s+1+2)^e ≤ C*3^e*(s+1)^e := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
  obtain ⟨m,u,hi,hn,hm⟩ := z203 (he s 1 r M T _ t ht) hb r (MonoidHom.id _)
  exact ⟨m,u,hi,hn,z750 T u hm⟩
def pVec {n : ℕ} (x : z2 n) : Fin n → ℚ := fun j => x.toAdd j
theorem z509 {n r : ℕ} (u : z2 n →* z2 r) (x : z2 n) :
    pVec (u x) = ∑ i, pVec x i • pVec (u (z8 i)) := by
  have h := z294 u x
  funext j
  have he := congrFun h j
  rw [Finset.sum_apply] at he
  unfold pVec
  rw [he, Finset.sum_apply]
  simp
theorem z664 {n : ℕ} (x : z2 n) (h : pVec x = 0) : x = 1 := by
  apply Multiplicative.toAdd.injective
  funext j
  simpa [pVec] using congrFun h j
theorem pClear {n : ℕ} (v : Fin n → ℚ) :
    ∃ (a : ℚ) (x : z2 n), a ≠ 0 ∧ pVec x = a • v := by
  classical
  suffices ∀ S : Finset (Fin n), ∃ a : ℚ, a ≠ 0 ∧
      ∀ i ∈ S, ∃ b : ℤ, (b : ℚ) = a * v i by
    obtain ⟨a,ha,h⟩ := this Finset.univ
    choose f hf using fun i => h i (Finset.mem_univ _)
    exact ⟨a,Multiplicative.ofAdd f,ha,funext hf⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha,h⟩ := ih
    let q := a * v i
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    refine ⟨q.den * a, mul_ne_zero hd ha, ?_⟩
    intro j hj
    rw [mul_assoc]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨q.num, ?_⟩
      change (q.num : ℚ) = q.den * q
      rw [mul_comm]
      exact (Rat.mul_den_eq_num q).symm
    · obtain ⟨b,hb⟩ := h j hj
      exact ⟨q.den * b, by push_cast; rw [hb]⟩
set_option maxHeartbeats 900000 in
theorem pDrop {n : ℕ} {F : Type} [AddCommGroup F] [Module ℚ F]
    [Module.Finite ℚ F] (f : (Fin n → ℚ) →ₗ[ℚ] F) :
    ∃ (m : ℕ) (u : z2 m →* z2 n), Function.Injective u ∧
      n ≤ m + Module.finrank ℚ F ∧ ∀ x, f (pVec (u x)) = 0 := by
  classical
  let m := Module.finrank ℚ (LinearMap.ker f)
  let b := Module.finBasis ℚ (LinearMap.ker f)
  choose a z ha hz using fun i : Fin m => pClear (b i).val
  obtain ⟨u,hu⟩ := z353 z fun _ _ => mul_comm _ _
  have he (x : z2 m) :
      pVec (u x) = ∑ i, (pVec x i * a i) • (b i).val := by
    rw [z509]
    simp only [hu, hz, mul_smul]
  have hker (x : z2 m) : f (pVec (u x)) = 0 := by
    rw [he,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,LinearMap.mem_ker.mp (b i).property,smul_zero]
  refine ⟨m,u,?_,?_,hker⟩
  · have hi (x) (h : u x = 1) : x = 1 := by
      have hs : ∑ i, (pVec x i * a i) • b i = 0 := by
        apply Subtype.ext
        change (LinearMap.ker f).subtype _ = (0 : Fin n → ℚ)
        rw [map_sum]
        simp only [map_smul, Submodule.subtype_apply, ← he, h]
        funext j
        simp [pVec]
      apply z664
      funext i
      have hl := congrArg (fun v => b.repr v i) hs
      have hp : pVec x i * a i = 0 := by
        simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using hl
      exact (mul_eq_zero.mp hp).resolve_right (ha i)
    intro x y heq
    exact div_eq_one.mp (hi (x/y) (by rw [map_div, heq]; exact div_eq_one.mpr rfl))
  · have hh := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_pi, Fintype.card_fin] at hh
    have hl := Submodule.finrank_le (LinearMap.range f)
    unfold m
    omega
theorem z533 {r : ℕ} {B : Type} [CommRing B] [Algebra ℚ B]
    (W : Submodule ℚ B) (ν : Fin r → ℤ) (X Y : Fin r → W)
    (h : ∑ i, (ν i : ℚ) • TensorProduct.tmul ℚ (X i) (Y i) = 0)
    {R : Type} [AddCommGroup R] [Module ℚ R] (f : B →ₗ[ℚ] B →ₗ[ℚ] R) :
    (∑ i, ν i • f (X i) (Y i)) = 0 := by
  let g : W →ₗ[ℚ] W →ₗ[ℚ] R := {
    toFun x := (f x).comp W.subtype
    map_add' := by
      intro x y
      ext z
      simp
    map_smul' := by
      intro c x
      ext z
      simp }
  have e := congrArg (TensorProduct.lift g) h
  simpa [map_sum, TensorProduct.lift.tmul, g, Int.cast_smul_eq_zsmul] using e
set_option maxHeartbeats 1100000 in
theorem z724 {r n h D : ℕ} {B : Type} [CommRing B] [Algebra ℚ B]
    (b : z2 r →* Bˣ) (W : Submodule ℚ B) (hf : Module.Finite ℚ W)
    (hd : Module.finrank ℚ W ≤ D)
    (hw : ∀ i, ∀ k ≤ h, z59 b i ^ k ∈ W ∧ z130 b i ^ k ∈ W)
    (v : z2 n →* z2 r) :
    ∃ (m : ℕ) (u : z2 m →* z2 n), Function.Injective u ∧
      n ≤ m + (h+1)*D^2 ∧ ∀ a, pKern (z59 b) (z130 b) (v (u a)).toAdd h := by
  classical
  let X (i : Fin r) (k : Fin (h+1)) : W :=
    ⟨z59 b i ^ k.val, (hw i _ (Nat.lt_succ_iff.mp k.isLt)).1⟩
  let Y (i : Fin r) (k : Fin (h+1)) : W :=
    ⟨z130 b i ^ k.val, (hw i _ (Nat.lt_succ_iff.mp k.isLt)).2⟩
  let Z (i : Fin r) (k : Fin (h+1)) := TensorProduct.tmul ℚ (X i k) (Y i k)
  obtain ⟨m,u,hi,hn,he⟩ := pDrop (n := n) (F := Fin (h+1) → TensorProduct ℚ W W)
    ((z269 Z).comp (z498 v))
  refine ⟨m,u,hi,hn.trans (Nat.add_le_add_left ?_ _),?_⟩
  · rw [Module.finrank_pi_fintype ℚ (M := fun _ : Fin (h+1) => TensorProduct ℚ W W)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      Module.finrank_tensorProduct, sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hd hd)
  · intro a R _ _ f k hk
    have eq : z498 v (pVec (u a)) = pVec (v (u a)) := (z509 v (u a)).symm
    have h' : z269 Z (pVec (v (u a))) = 0 := by
      rw [← eq]
      exact he a
    let l : Fin (h+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hs := congrFun h' l
    change (∑ i, pVec (v (u a)) i • Z i) l = 0 at hs
    rw [Finset.sum_apply] at hs
    exact z533 W _ (fun i => X i l) (fun i => Y i l) hs f
section
open Polynomial
def pLogD {R : Type} [CommRing R] (D : R →+ R)
    (h : ∀ x y, D (x*y) = D x * y + x * D y) : Rˣ →* Multiplicative R where
  toFun x := Multiplicative.ofAdd (D x.val * x.inv)
  map_one' := by
    have e := h 1 1
    simp at e
    change D 1 * 1 = 0
    rw [e,zero_mul]
  map_mul' := by
    intro x y
    change D ((x : R)*y) * (y.inv*x.inv) = D x.val * x.inv + D y.val * y.inv
    rw [h]
    calc
      _ = D x.val * x.inv * ((y : R) * y.inv) +
          D y.val * y.inv * ((x : R) * x.inv) := by ring
      _ = _ := by rw [y.val_inv,x.val_inv,mul_one,mul_one]
theorem z328 {r : ℕ} {R : Type} [CommRing R] (D : R →+ R)
    (hd : ∀ x y, D (x*y) = D x * y + x * D y)
    (b : z2 r →* Rˣ) (a : z2 r)
    (hz : ∑ i, a.toAdd i • (D (z59 b i) * z130 b i) = 0) :
    D (b a).val = 0 := by
  have e := z294 ((pLogD D hd).comp b) a
  change D (b a).val * (b a).inv = ∑ i, a.toAdd i • (D (z59 b i) * z130 b i) at e
  rw [hz] at e
  have h := congrArg (fun x => x * (b a).val) e
  simpa [mul_assoc] using h
def pPair {B R : Type} [CommRing B] [CommRing R] [Algebra ℚ B] [Algebra ℚ R]
    (f g : B →ₗ[ℚ] R) : B →ₗ[ℚ] B →ₗ[ℚ] R :=
  ((LinearMap.mul ℚ R).comp f).compl₂ g
theorem z599 {r h : ℕ} {B E : Type} [CommRing B] [Field E]
    [Algebra ℚ B] [Algebra ℚ E] (b : z2 r →* Bˣ) (σ : B →ₐ[ℚ] E)
    (a : z2 r) (hpos : 1 ≤ h) (hk : pKern (z59 b) (z130 b) a.toAdd h)
    (δ : Derivation ℚ E E) : δ (σ (b a)) = 0 := by
  let u := (Units.map σ.toMonoidHom).comp b
  have hd (x y : E) : δ (x*y) = δ x * y + x * δ y := by
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  apply z328 δ.toLinearMap.toAddMonoidHom hd u a
  have he := hk E (pPair (δ.toLinearMap.comp σ.toLinearMap) σ.toLinearMap) 1 hpos
  simp only [pow_one] at he
  exact he
def z166 {R : Type} [CommRing R] (d : R) (h : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range h, C ((-d)^k) * X^k
theorem z663 {R : Type} [CommRing R] (d : R) (h : ℕ) :
    (1+C d * X) * z166 d h = 1 - C ((-d)^h) * X^h := by
  induction h with
  | zero => simp [z166]
  | succ h ih =>
    have e : z166 d (h+1) = z166 d h + C ((-d)^h) * X^h :=
      Finset.sum_range_succ _ h
    rw [e,mul_add,ih,pow_succ (-d),map_mul,map_neg,pow_succ X h]
    ring
def z438 {R : Type} [CommRing R] (d : R) (h : ℕ) (hd : d^h = 0) :
    (Polynomial R)ˣ :=
  Units.mkOfMulEqOne (1+C d*X) (z166 d h) (by
    rw [z663, neg_pow, hd, mul_zero, map_zero, zero_mul, sub_zero])
theorem z635 {R : Type} [CommRing R] (d : R) (h : ℕ) (hd : d^h = 0) :
    derivative (z438 d h hd).val * (z438 d h hd).inv =
      ∑ k ∈ Finset.range h, C ((-1)^k * d^(k+1)) * X^k := by
  change derivative (1+C d * X) * z166 d h = _
  rw [map_add,derivative_one,zero_add,derivative_mul,derivative_C,zero_mul,
    zero_add,derivative_X,mul_one,z166,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc,← map_mul,neg_pow,pow_succ d k]
  congr 2
  ring
theorem z300 {R : Type} [CommRing R] [Algebra ℚ R] (p : Polynomial R)
    (hp : derivative p = 0) : p = C (p.coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      have h := congrArg (fun x : Polynomial R => x.coeff n) hp
      simp only [coeff_derivative,coeff_zero] at h
      rw [coeff_C, if_neg (Nat.succ_ne_zero n)]
      have hc : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hm : ((n+1 : ℕ) : ℚ) • p.coeff (n+1) = 0 := by
        rw [Algebra.smul_def, map_natCast,mul_comm]
        simpa using h
      exact (smul_eq_zero.mp hm).resolve_left hc
theorem z476 {R : Type} [CommRing R] [Algebra ℚ R] (p : Polynomial R)
    (hp : derivative p = 0) : eval 1 p = eval 0 p := by
  rw [z300 p hp,eval_C,eval_C]
set_option maxHeartbeats 1300000 in
theorem z675 {r h : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (b : z2 r →* Rˣ) (d : Fin r → R)
    (hd : ∀ i, d i ^ h = 0) (hb : ∀ i, z59 b i = 1 + d i) (a : z2 r)
    (hm : ∀ j ≤ h, ∑ i, a.toAdd i • (d i)^j = 0) : b a = 1 := by
  classical
  obtain ⟨u,hu⟩ := z353 (fun i => z438 (d i) h (hd i)) (fun _ _ => mul_comm _ _)
  let v (x : R) := (Units.map (evalRingHom x).toMonoidHom).comp u
  have h1 : v 1 a = b a := by
    apply z610 (v 1) b _ a
    intro i
    apply Units.ext
    change eval 1 (u (z8 i)).val = z59 b i
    rw [hu,hb]
    change eval 1 (1+C (d i) * X) = _
    simp
  have h0 : v 0 a = 1 := by
    apply z610 (v 0) 1 _ a
    intro i
    apply Units.ext
    change eval 0 (u (z8 i)).val = 1
    rw [hu]
    change eval 0 (1+C (d i) * X) = _
    simp
  rw [← h1, ← h0]
  apply Units.ext
  apply z476
  apply z328 derivative.toAddMonoidHom (fun _ _ => derivative_mul) u a
  change (∑ i, a.toAdd i • (derivative (u (z8 i)).val * (u (z8 i)).inv)) = 0
  simp only [hu,z635,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have he := hm (k+1) (Finset.mem_range.mp hk)
  have hv (i) : a.toAdd i • (C ((-1:R)^k * d i^(k+1)) * X^k) =
      C ((-1:R)^k * (a.toAdd i • d i^(k+1))) * X^k := by
    rw [mul_smul_comm,map_zsmul,smul_mul_assoc]
  simp only [hv,← Finset.sum_mul,← map_sum,← Finset.mul_sum,he,mul_zero,map_zero,zero_mul]
theorem pRatio {r h : ℕ} {B R : Type} [CommRing B] [Algebra ℚ B]
    [CommRing R] [Algebra ℚ R] (b : z2 r →* Bˣ)
    (f g : B →ₐ[ℚ] R) (hn : ∀ x, (f x - g x)^h = 0)
    (a : z2 r) (hk : pKern (z59 b) (z130 b) a.toAdd h) :
    f (b a) = g (b a) := by
  let u := (Units.map f.toMonoidHom).comp b
  let v := (Units.map g.toMonoidHom).comp b
  let d (i) := (f (z59 b i) - g (z59 b i)) * g (z130 b i)
  have hd (i) : d i ^ h = 0 := by unfold d; rw [mul_pow,hn,zero_mul]
  have hb (i) : z59 (u/v) i = 1+d i := by
    change f (z59 b i) * g (z130 b i) = _
    have he : z59 b i * z130 b i = 1 := (b (z8 i)).val_inv
    unfold d
    rw [sub_mul,← map_mul,he,map_one]
    abel
  have hm (j) (hj : j ≤ h) : (∑ i, a.toAdd i • (1+d i)^j) = 0 := by
    have he := hk R (pPair f.toLinearMap g.toLinearMap) j hj
    change (∑ i, a.toAdd i • (f (z59 b i ^ j) * g (z130 b i ^ j))) = 0 at he
    have hu (i) : f (z59 b i) * g (z130 b i) = 1 + d i := hb i
    simpa only [map_pow,← mul_pow,hu] using he
  have he := z675 (u/v) d hd hb a (z680 _ _ hm)
  change u a / v a = 1 at he
  exact congrArg (fun x : Rˣ => x.val) (div_eq_one.mp he)
end
def z310 {m : ℕ} {E : Type} [Field E] [Algebra ℚ E]
    (σ : z94 m →ₐ[ℚ] E) (h : ℕ) : Prop :=
  (∀ x, ∀ δ : Derivation ℚ E E, δ (σ x) = 0) →
    ∃ χ : z199 m, Module.Finite ℚ χ.range ∧ Module.finrank ℚ χ.range ≤ h ∧
      ∀ x, χ x = 0 → σ x = 0
def z597 {r : ℕ} {B : Type} [CommRing B] [Algebra ℚ B]
    (b : z2 r →* Bˣ) (h : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (E : Type) (_ : Field E) (_ : Algebra ℚ E)
    (σ : ι → B →ₐ[ℚ] E)
    (R : ι → Type) (_ : ∀ i, CommRing (R i)) (_ : ∀ i, Algebra ℚ (R i))
    (f : ∀ i, B →ₐ[ℚ] R i) (c : ∀ i, E →ₐ[ℚ] R i),
    Fintype.card ι ≤ h ∧
    (∀ i m (u : z2 m →* z2 r), z310 ((σ i).comp (z83 b u)) h) ∧
    (∀ i x, (f i x - c i (σ i x))^h = 0) ∧ (∀ x, (∀ i, f i x = 0) → x = 0)
def z405 {d r : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (h D : ℕ) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B)
    (b : z2 r →* Bˣ) (W : Submodule ℚ B),
    Module.Finite ℚ W ∧ Module.finrank ℚ W ≤ D ∧
    (∀ i, ∀ k ≤ h, z59 b i ^ k ∈ W ∧ z130 b i ^ k ∈ W) ∧
    (∀ m (u : z2 m →* z2 r) w, z83 b u w = 0 → z39 T u w = 0) ∧
    z597 b h
def z295 : Prop :=
  ∀ (d s L r : ℕ) (M : Type) [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M))
    (π : z13 d s →ₗ[z1 d] M)
    (t : z55 r → Module.End (z1 d) (z13 d s)),
    z142 T L π t → z290 (d := d) M →
    z405 T (s^2+1) (s^2 * (1 + (s^2+1)*L)^d)
theorem z622 {m : ℕ} {E : Type} [Field E] [Algebra ℚ E]
    (σ : z94 m →ₐ[ℚ] E) (he : ∀ a, ∀ δ : Derivation ℚ E E, δ (σ (z69 a)) = 0) :
    ∀ x, ∀ δ : Derivation ℚ E E, δ (σ x) = 0 := by
  intro x δ
  induction x using MonoidAlgebra.induction_on with
  | of a => exact he a δ
  | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | smul c a ha =>
    change δ.toLinearMap (σ (c • a)) = 0
    rw [map_smul,map_smul]
    change c • δ (σ a) = 0
    rw [ha,Algebra.smul_def,mul_zero]
set_option maxHeartbeats 1300000 in
theorem z566 {d r h D : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) (hh : 1 ≤ h) (H : z405 T h D) :
    z162 T ((h+1)*D^2+h^2) := by
  classical
  obtain ⟨B,_,_,b,W,hf,hd,hw,hw',ι,fi,E,_,_,σ,R,_,_,f,c,hc,ht,hn,hz⟩ := H
  intro n v
  obtain ⟨m,u,hi,hr,hk⟩ := z724 b W hf hd hw v
  let y := v.comp u
  let g := z83 b y
  have hσ (i) : ∀ x, ∀ δ : Derivation ℚ E E, δ (((σ i).comp g) x) = 0 := by
    apply z622
    intro a δ
    rw [AlgHom.comp_apply,show g (z69 a) = (b (y a)).val from z198 b y a]
    exact z599 b (σ i) (y a) hh (hk a) δ
  choose χ hχ hdim he using fun i => ht i m y (hσ i)
  refine ⟨m,u,hi,by omega,ι,fi,χ,hχ,?_,?_⟩
  · calc
      _ ≤ ∑ _i : ι, h := Finset.sum_le_sum fun i _ => hdim i
      _ = Fintype.card ι * h := by simp
      _ ≤ h^2 := by rw [sq]; exact Nat.mul_le_mul_right h hc
      _ ≤ _ := Nat.le_add_left _ _
  · intro w hχw
    apply hw'
    apply hz
    intro i
    have e : (f i).comp g = ((c i).comp (σ i)).comp g := by
      apply AlgHom.ext
      apply z550
      intro a
      rw [AlgHom.comp_apply,AlgHom.comp_apply, show g (z69 a) = (b (y a)).val
        from z198 b y a]
      exact pRatio b (f i) ((c i).comp (σ i)) (hn i) (y a) (hk a)
    change ((f i).comp g) w = 0
    rw [e]
    change c i (((σ i).comp g) w) = 0
    rw [he i w (hχw i),map_zero]
theorem z630 (s L d : ℕ) :
    (s^2+1+1)*(s^2*(1+(s^2+1)*L)^d)^2+(s^2+1)^2 ≤ 2*(s+L+2)^(6+6*d) := by
  let n := s+L+2
  have hn : 0 < n := by unfold n; omega
  have h : s^2+1+1 ≤ n^2 := by unfold n; ring_nf; omega
  have h' : 1+(s^2+1)*L ≤ n^3 := by unfold n; ring_nf; omega
  have h'' : s^2*(1+(s^2+1)*L)^d ≤ n^(2+3*d) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h' d)
  rw [two_mul ( (s+L+2)^(6+6*d) )]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul h (Nat.pow_le_pow_left h'' 2)).trans
    rw [← pow_mul, ← pow_add, show 2+(2+3*d)*2 = 6+6*d by omega]
  · apply (Nat.pow_le_pow_left (show s^2+1 ≤ n^2 by omega) 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hn (by omega)
theorem z553 (hb : z295) : z311 := by
  intro d
  refine ⟨2,6+6*d,?_⟩
  intro s L r M _ _ _ _ T π t hp hf
  exact z203 (z566 T (Nat.le_add_left _ _) (hb d s L r M T π t hp hf))
    (z630 s L d)
def z210 {R X V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (t : X → V) (S : Finset X) : Submodule R V :=
  Submodule.span R (t '' (S : Set X))
theorem pSolve {R X ι : Type} [CommRing R] [IsDomain R] (I : Finset ι)
    (t : X → ι → R) (ht : ∀ x i, i ∉ I → t x i = 0) :
    ∃ S : Finset X, S.card ≤ I.card ∧ ∀ x, ∃ c : R, c ≠ 0 ∧ c • t x ∈ z210 (R := R) t S := by
  classical
  induction I using Finset.induction_on generalizing t with
  | empty =>
    refine ⟨∅,le_rfl,fun x => ⟨1,one_ne_zero,?_⟩⟩
    have h : t x = 0 := funext fun i => ht _ _ (by simp)
    rw [h,smul_zero]
    exact Submodule.zero_mem _
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    by_cases h : ∀ x, t x i = 0
    · obtain ⟨S,hS,hs⟩ := ih t (by
        intro x j hj
        by_cases he : j = i
        · exact he.symm ▸ h x
        · exact ht x j (by simp [hj,he]))
      exact ⟨S,hS.trans (Nat.le_succ _),hs⟩
    push Not at h
    obtain ⟨y,hy⟩ := h
    let u (x : X) : ι → R := t y i • t x - t x i • t y
    have hu (x j) (hj : j ∉ I) : u x j = 0 := by
      by_cases he : j = i
      · subst j
        simp [u,mul_comm]
      · have hj' : j ∉ insert i I := by simp [hj,he]
        simp [u,ht _ j hj']
    obtain ⟨S,hS,hs⟩ := ih u hu
    let T := insert y S
    let W := z210 (R := R) t T
    have hw (x) (hx : x ∈ T) : t x ∈ W := Submodule.subset_span ⟨x,hx,rfl⟩
    have hw' : t y ∈ W := hw _ (Finset.mem_insert_self _ _)
    have he : z210 (R := R) u S ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact W.sub_mem (W.smul_mem _ (hw x (Finset.mem_insert_of_mem hx))) (W.smul_mem _ hw')
    refine ⟨T,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS),?_⟩
    intro x
    obtain ⟨c,hc,hcx⟩ := hs x
    refine ⟨c*t y i,mul_ne_zero hc hy,?_⟩
    have hh := W.add_mem (he hcx) (W.smul_mem c (W.smul_mem (t x i) hw'))
    rwa [show u x = t y i • t x - t x i • t y from rfl, smul_sub, sub_add_cancel, ← mul_smul] at hh
def z229 {d : ℕ} (S : Submodule ℚ z43) (p : MvPolynomial (Fin d) z43) : Prop :=
  ∀ m, MvPolynomial.coeff m p ∈ S
theorem z543 {d : ℕ} (S : Submodule ℚ z43)
    (p : MvPolynomial (Fin d) z43) (hp : z229 S p) (c : z1 d) :
    z229 S (MvPolynomial.map (algebraMap ℚ z43) c * p) := by
  intro m
  rw [MvPolynomial.coeff_mul]
  apply S.sum_mem
  intro k _
  rw [MvPolynomial.coeff_map,← Algebra.smul_def]
  exact S.smul_mem _ (hp _)
theorem z585 {d : ℕ} (S : Submodule ℚ z43) (c : z1 d)
    (hc : c ≠ 0) (x : z43)
    (h : z229 S (MvPolynomial.map (algebraMap ℚ z43) c * MvPolynomial.C x)) :
    x ∈ S := by
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hc
  have hn := MvPolynomial.mem_support_iff.mp hm
  have e := h m
  have he (p : MvPolynomial (Fin d) z43) : p * MvPolynomial.C x = x • p := by
    rw [Algebra.smul_def,mul_comm]
    rfl
  rw [he,MvPolynomial.coeff_smul,MvPolynomial.coeff_map,smul_eq_mul,
    mul_comm x,← Algebra.smul_def] at e
  simpa [← mul_smul, inv_mul_cancel₀ hn] using S.smul_mem (MvPolynomial.coeff m c)⁻¹ e
theorem z544 {d : ℕ} {E X ι : Type} [Field E] [Algebra (z1 d) E]
    (j : MvPolynomial (Fin d) z43 →+* E) (_hj : Function.Injective j)
    (he : ∀ c : z1 d, algebraMap (z1 d) E c = j (MvPolynomial.map (algebraMap ℚ z43) c))
    (t : X → ι → z1 d) (L : (ι → z1 d) →ₗ[z1 d] E) (χ : X → z43)
    (hl : ∀ x, L (t x) = j (MvPolynomial.C (χ x))) (S : Finset X)
    (y : ι → z1 d) (hy : y ∈ z210 (R := z1 d) t S) :
    ∃ p : MvPolynomial (Fin d) z43, z229 (z210 (R := ℚ) χ S) p ∧ L y = j p := by
  let W := z210 (R := ℚ) χ S
  unfold z210 at hy
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,hx,rfl⟩ := ha
    refine ⟨MvPolynomial.C (χ x),?_,hl x⟩
    intro m
    rw [MvPolynomial.coeff_C]
    split
    · exact Submodule.subset_span ⟨x,hx,rfl⟩
    · exact W.zero_mem
  | zero => exact ⟨0,fun _ => by rw [MvPolynomial.coeff_zero]; exact W.zero_mem,
      by rw [map_zero,map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,hp,ep⟩ := ha
    obtain ⟨q,hq,eq⟩ := hb
    exact ⟨p+q,fun m => by rw [MvPolynomial.coeff_add]; exact W.add_mem (hp m) (hq m),
      by rw [map_add,ep,eq,map_add]⟩
  | smul c a _ ha =>
    obtain ⟨p,hp,ep⟩ := ha
    exact ⟨_,z543 _ _ hp c,by rw [map_smul,Algebra.smul_def,he,ep,map_mul]⟩
set_option maxHeartbeats 1300000 in
theorem z464 {d m : ℕ} {E ι : Type} [Field E] [Algebra (z1 d) E]
    [Fintype ι] (j : MvPolynomial (Fin d) z43 →+* E) (hj : Function.Injective j)
    (he : ∀ c : z1 d, algebraMap (z1 d) E c = j (MvPolynomial.map (algebraMap ℚ z43) c))
    (L : (ι → z1 d) →ₗ[z1 d] E) (χ : z199 m)
    (hl : ∀ x, ∃ y, L y = j (MvPolynomial.C (χ x))) :
    Module.Finite ℚ χ.range ∧ Module.finrank ℚ χ.range ≤ Fintype.card ι := by
  classical
  choose t ht using hl
  obtain ⟨S,hS,h⟩ := pSolve (Finset.univ : Finset ι) t (by simp)
  let W := z210 (R := ℚ) χ S
  have hle : χ.range.toSubmodule ≤ W := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,hc,hcx⟩ := h x
    obtain ⟨p,hp,heq⟩ := z544 j hj he t L χ ht S _ hcx
    rw [map_smul,Algebra.smul_def,he,ht,← map_mul] at heq
    rw [← hj heq] at hp
    exact z585 W c hc _ hp
  have hw : W = Submodule.span ℚ (↑(S.image χ) : Set z43) := by
    simp [W,z210]
  have _ : Module.Finite ℚ W := by
    rw [hw]
    exact Module.Finite.span_of_finite ℚ (Finset.finite_toSet _)
  have hd : Module.finrank ℚ W ≤ S.card := by
    rw [hw]
    apply (finrank_span_le_card _).trans
    simpa using (Finset.card_image_le (s := S) (f := χ))
  let g := Submodule.inclusion hle
  have hi := Submodule.inclusion_injective hle
  refine ⟨Module.Finite.of_injective g hi,?_⟩
  apply (LinearMap.finrank_le_finrank_of_injective hi).trans
  exact hd.trans (by simpa using hS)
def z289 {E B : Type} [Field E] [CommRing B] [Algebra E B]
    (σ : B →ₐ[E] E) : Ideal B where
  carrier := {x | ∃ y, σ y = 1 ∧ y*x = 0}
  zero_mem' := ⟨1,map_one _,mul_zero _⟩
  add_mem' := by
    rintro a b ⟨x,hx,hxa⟩ ⟨y,hy,hyb⟩
    refine ⟨x*y, by rw [map_mul,hx,hy,one_mul],?_⟩
    calc
      x*y*(a+b) = y*(x*a)+x*(y*b) := by ring
      _ = 0 := by rw [hxa,hyb,mul_zero,mul_zero,add_zero]
  smul_mem' := by
    rintro c a ⟨x,hx,hxa⟩
    exact ⟨x,hx,by rw [smul_eq_mul,mul_left_comm,hxa,mul_zero]⟩
theorem z482 {E B : Type} [Field E] [CommRing B] [Algebra E B]
    [Module.Finite E B] (σ : B →ₐ[E] E)
    (x : B) (h : ℕ) (hd : Module.finrank E B ≤ h) :
    (x - algebraMap E B (σ x))^h ∈ z289 σ := by
  let y := x - algebraMap E B (σ x)
  let f (k : ℕ) : Module.End E B := LinearMap.mul E B (y^k)
  let S (k : ℕ) := LinearMap.range (f k)
  have hle (k) : S (k+1) ≤ S k := by
    rintro _ ⟨v,rfl⟩
    exact ⟨y*v, by change y^k * (y*v) = y^(k+1)*v; rw [pow_succ,mul_assoc]⟩
  have hex : ∃ k ≤ h, S k ≤ S (k+1) := by
    by_contra! hh
    have hl (k : ℕ) (hk : k ≤ h) : Module.finrank E (S (k+1)) < Module.finrank E (S k) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (hle k) (hh k hk))
    have hu (k : ℕ) (hk : k ≤ h+1) : Module.finrank E (S k) + k ≤ h := by
      induction k with
      | zero => exact (Submodule.finrank_le _).trans hd
      | succ k ih =>
        have a := ih (by omega)
        have b := hl k (by omega)
        omega
    have := hu (h+1) le_rfl
    omega
  obtain ⟨k,hk,he⟩ := hex
  obtain ⟨v,hv⟩ := he (show y^k ∈ S k from ⟨1,mul_one _⟩)
  change y^(k+1)*v = y^k at hv
  have hy : σ y = 0 := by simp [y]
  refine ⟨1-y*v,by rw [map_sub,map_one,map_mul,hy,zero_mul,sub_zero],?_⟩
  change (1-y*v)*y^h = 0
  conv_lhs => rhs; rw [← Nat.add_sub_of_le hk, pow_add]
  rw [← mul_assoc]
  have hz : (1-y*v)*y^k = 0 := by
    calc
      _ = y^k - y^(k+1)*v := by rw [pow_succ]; ring
      _ = 0 := sub_eq_zero.mpr hv.symm
  rw [hz,zero_mul]
theorem pLook {E B : Type} [Field E] [IsAlgClosed E] [CommRing B] [Algebra E B]
    [Module.Finite E B] (x : B) (hx : x ≠ 0) :
    ∃ σ : B →ₐ[E] E, x ∉ z289 σ := by
  let J := LinearMap.ker (LinearMap.mul B B x)
  have hJ : J ≠ ⊤ := by
    intro he
    have h : (1 : B) ∈ J := he.symm ▸ Submodule.mem_top
    have hu : x * 1 = 0 := LinearMap.mem_ker.mp h
    exact hx ((mul_one x).symm.trans hu)
  obtain ⟨I,hI,hJI⟩ := Ideal.exists_le_maximal J hJ
  let _ : I.IsMaximal := hI
  let _ : Field (B ⧸ I) := Ideal.Quotient.field I
  let g : B ⧸ I →ₐ[E] E := IsAlgClosed.lift
  let σ := g.comp (Ideal.Quotient.mkₐ E I)
  refine ⟨σ,?_⟩
  rintro ⟨y,hy,hyx⟩
  have h : y ∈ J := LinearMap.mem_ker.mpr (show x*y = 0 by rwa [mul_comm])
  have he : Ideal.Quotient.mkₐ E I y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hJI h)
  change g (Ideal.Quotient.mkₐ E I y) = 1 at hy
  rw [he,map_zero] at hy
  exact zero_ne_one hy
theorem z452 {E B : Type} [Field E] [CommRing B] [Algebra E B]
    [Module.Finite E B] (S : Finset (B →ₐ[E] E)) :
    S.card ≤ Module.finrank E B := by
  classical
  let L : B →ₗ[E] (↥S → E) := LinearMap.pi (fun i => i.val.toLinearMap)
  have hsep (i : ↥S) : ∃ x : B, L x = Pi.single i 1 := by
    have h (j : ↥S) : ∃ x : B, i.val x = 1 ∧ (j ≠ i → j.val x = 0) := by
      by_cases e : j = i
      · exact ⟨1,map_one _,fun n => (n e).elim⟩
      obtain ⟨y,hy⟩ : ∃ y, i.val y ≠ j.val y := by
        by_contra! h
        exact e (Subtype.ext (AlgHom.ext h)).symm
      refine ⟨(i.val y - j.val y)⁻¹ • (y - algebraMap E B (j.val y)), ?_, ?_⟩
      · rw [map_smul,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,
          smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hy)]
      · intro _
        simp
    choose a ha hb using h
    refine ⟨∏ j, a j, ?_⟩
    funext j
    change j.val (∏ k, a k) = _
    rw [map_prod,Pi.single_apply]
    by_cases heq : j = i
    · subst j
      simp [ha]
    · rw [if_neg heq]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hb j heq)
  choose x hx using hsep
  have hs : Function.Surjective L := by
    intro f
    refine ⟨∑ i, f i • x i, ?_⟩
    rw [map_sum]
    simp only [map_smul,hx]
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hs
theorem z528 {E B : Type} [Field E] [CommRing B] [Algebra E B]
    [Module.Finite E B] :
    ∃ (_ : Fintype (B →ₐ[E] E)), Fintype.card (B →ₐ[E] E) ≤ Module.finrank E B := by
  classical
  have hs : Set.Finite (Set.univ : Set (B →ₐ[E] E)) := by
    by_contra h
    obtain ⟨S,_,he⟩ := Set.Infinite.exists_subset_card_eq
      (show (Set.univ : Set (B →ₐ[E] E)).Infinite from h) (Module.finrank E B + 1)
    have := z452 S
    omega
  let _ : Finite (B →ₐ[E] E) := Set.finite_univ_iff.mp hs
  let _ := Fintype.ofFinite (B →ₐ[E] E)
  exact ⟨inferInstance, by simpa using z452 (E := E) (B := B) Finset.univ⟩
set_option maxHeartbeats 1200000 in
theorem z489 {r h : ℕ} {E B : Type} [Field E] [IsAlgClosed E]
    [Algebra ℚ E] [CommRing B] [Algebra ℚ B] [Algebra E B] [IsScalarTower ℚ E B]
    [Module.Finite E B] (b : z2 r →* Bˣ) (hd : Module.finrank E B ≤ h)
    (hc : ∀ (σ : B →ₐ[E] E) m (u : z2 m →* z2 r),
      z310 ((σ.restrictScalars ℚ).comp (z83 b u)) h) :
    z597 b h := by
  obtain ⟨fi,hc'⟩ := z528 (E := E) (B := B)
  let R (σ : B →ₐ[E] E) := B ⧸ z289 σ
  let f (σ : B →ₐ[E] E) := Ideal.Quotient.mkₐ ℚ (z289 σ)
  let c (σ : B →ₐ[E] E) : E →ₐ[ℚ] R σ := (f σ).comp (IsScalarTower.toAlgHom ℚ E B)
  refine ⟨B →ₐ[E] E, fi, E, inferInstance, inferInstance, fun σ => σ.restrictScalars ℚ,
    R, fun σ => inferInstanceAs (CommRing (B ⧸ z289 σ)),
    fun σ => inferInstanceAs (Algebra ℚ (B ⧸ z289 σ)),
    f, c, hc'.trans hd, hc, ?_, ?_⟩
  · intro σ x
    change (f σ x - f σ (algebraMap E B (σ x)))^h = 0
    rw [← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (z482 σ x h hd)
  · intro x hx
    by_contra hne
    obtain ⟨σ,hσ⟩ := pLook (E := E) x hne
    exact hσ (Ideal.Quotient.eq_zero_iff_mem.mp (hx σ))
theorem z636 {d s : ℕ} (J : Submodule (z1 d) (z13 d s)) :
    ∃ (S : Finset (Fin s)) (A : PMat d s), A.det ≠ 0 ∧
      (∀ j ∈ S, pCol A j ∈ J) ∧ J ≤ z287 S A := by
  classical
  let X := Finset.univ.filter (fun S : Finset (Fin s) =>
    ∃ A : PMat d s, A.det ≠ 0 ∧ ∀ j ∈ S, pCol A j ∈ J)
  have hX : X.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,by simp,by simp⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image X Finset.card hX
  obtain ⟨A,hA,hc⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨S,A,hA,hc,?_⟩
  intro y hy j hj
  rw [Matrix.cramer_apply]
  by_contra hn
  have hx : insert j S ∈ X := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.updateCol j y,hn,?_⟩
    intro k hk
    by_cases he : k = j
    · subst k
      have heq : pCol (A.updateCol j y) j = y := by
        funext i
        simp [pCol]
      exact heq.symm ▸ hy
    · have heq : pCol (A.updateCol j y) k = pCol A k := by
        funext i
        simp [pCol, he]
      rw [heq]
      exact hc k ((Finset.mem_insert.mp hk).resolve_left he)
  have h := hmax _ hx
  rw [Finset.card_insert_of_notMem hj] at h
  omega
theorem z463 {d s : ℕ} {M E : Type} [AddCommGroup M]
    [Module (z1 d) M] [Field E] [Algebra (z1 d) E]
    (he : Function.Injective (algebraMap (z1 d) E))
    (π : z13 d s →ₗ[z1 d] M) (hp : Function.Surjective π)
    (hf : z290 (d := d) M) (x : M)
    (hx : ∀ v : M →ₗ[z1 d] E, v x = 0) : x = 0 := by
  classical
  obtain ⟨S,A,ha,hc,hj⟩ := z636 (LinearMap.ker π)
  choose g hg using hp
  have h : g x ∈ z287 S A := by
    intro j hj'
    let f := (LinearMap.proj j).comp A.cramer
    have h0 (a b : z13 d s) (heq : π a = π b) : f a = f b := by
      have hab := hj (show a-b ∈ LinearMap.ker π by rw [LinearMap.mem_ker,map_sub,heq,sub_self])
      exact sub_eq_zero.mp ((map_sub f a b).symm.trans (hab j hj'))
    let l : M →ₗ[z1 d] z1 d := {
      toFun y := f (g y)
      map_add' y z := by
        rw [h0 _ (g y+g z) (by rw [map_add,hg,hg,hg]),map_add]
      map_smul' c y := by
        rw [h0 _ (c • g y) (by rw [map_smul,hg,hg]),map_smul]
        rfl }
    apply he
    rw [map_zero]
    exact hx ((Algebra.linearMap (z1 d) E).comp l)
  have hm := LinearMap.mem_ker.mp (pAdj S A _ hc (g x) h)
  rw [map_smul,hg] at hm
  exact hf _ ha _ hm
abbrev z209 (d : ℕ) (M E : Type) [AddCommGroup M]
    [Module (z1 d) M] [Field E] [Algebra (z1 d) E] := M →ₗ[z1 d] E
def z288 {d s : ℕ} {M E : Type} [AddCommGroup M]
    [Module (z1 d) M] [Field E] [Algebra (z1 d) E]
    (π : z13 d s →ₗ[z1 d] M) : z209 d M E →ₗ[E] (Fin s → E) where
  toFun v i := v (π (Pi.single i 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem z254 {d s : ℕ} {M E : Type} [AddCommGroup M]
    [Module (z1 d) M] [Field E] [Algebra (z1 d) E]
    (π : z13 d s →ₗ[z1 d] M) (hp : Function.Surjective π) :
    Function.Injective (z288 (E := E) π) := by
  intro v w he
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hp x
  rw [z348,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  exact congrArg (y i • ·) (congrFun he i)
def z264 {d r : ℕ} {M E : Type} [AddCommGroup M]
    [Module (z1 d) M] [Field E] [Algebra (z1 d) E]
    (T : z2 r →* (M ≃ₗ[z1 d] M)) :
    z2 r →* Module.End E (z209 d M E) where
  toFun a := {
    toFun v := v.comp (T a).toLinearMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    change v (T 1 x) = v x
    rw [map_one]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    change v (T (a*b) x) = v (T b (T a x))
    rw [mul_comm a, map_mul]
    rfl
theorem z416 {r : ℕ} {E V : Type} [Field E] [Algebra ℚ E]
    [AddCommGroup V] [Module E V] [Module ℚ V] [IsScalarTower ℚ E V]
    (Z : z2 r →* Module.End E V) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B) (_ : Algebra E B)
      (_ : IsScalarTower ℚ E B) (b : z2 r →* Bˣ)
      (g : B →ₐ[E] Module.End E V), Function.Injective g ∧ ∀ a, g (b a) = Z a := by
  let H := MonoidAlgebra.lift E (Module.End E V) (z2 r) Z
  let A := H.range
  let _ : CommRing A := { (inferInstance : Ring A) with
    mul_comm := by
      rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      apply Subtype.ext
      change H x * H y = H y * H x
      rw [← map_mul,← map_mul,mul_comm] }
  let a : z2 r →* A := H.rangeRestrict.toMonoidHom.comp (MonoidAlgebra.of E _)
  let b : z2 r →* (↥A)ˣ := {
    toFun x := ⟨a x, a x⁻¹, by rw [← map_mul,mul_inv_cancel,map_one],
      by rw [← map_mul,inv_mul_cancel,map_one]⟩
    map_one' := Units.ext (map_one a)
    map_mul' := fun x y => Units.ext (map_mul a x y) }
  let _ : Algebra ℚ A := inferInstanceAs (Algebra ℚ ↥(A.restrictScalars ℚ))
  refine ⟨A,inferInstance,inferInstance,inferInstance,?_,b,A.val,
    fun _ _ h => Subtype.ext h,?_⟩
  · exact IsScalarTower.of_algebraMap_eq fun c => by
      apply Subtype.ext
      exact IsScalarTower.algebraMap_apply ℚ E (Module.End E V) c
  · intro x
    change H (MonoidAlgebra.of E _ x) = _
    unfold H
    rw [MonoidAlgebra.lift_of]
abbrev z82 (s : ℕ) := Fin s × Fin s
def z261 {d s : ℕ} {E : Type} [Field E] [Algebra (z1 d) E]
    (t : Fin s → z13 d s) : z82 s → E :=
  fun ij => algebraMap (z1 d) E (t ij.1 ij.2)
theorem z723 {s : ℕ} {B E V : Type} [Field E] [CommRing B]
    [Algebra E B] [AddCommGroup V] [Module E V]
    (g : B →ₐ[E] Module.End E V) (hg : Function.Injective g)
    (l : V →ₗ[E] (Fin s → E)) (hl : Function.Injective l) :
    ∃ F : (z82 s → E) →ₗ[E] B, ∀ (z : z82 s → E) (b : B),
      (∀ v i, l (g b v) i = ∑ j, z (i,j) * l v j) → F z = b := by
  classical
  let f (i : Fin s) : V →ₗ[E] E := (LinearMap.proj i).comp l
  let A : B →ₗ[E] (Fin s → (V →ₗ[E] E)) := {
    toFun b i := (f i).comp (g b)
    map_add' := by
      intro a b
      funext i
      apply LinearMap.ext
      intro v
      simp
    map_smul' := by
      intro c a
      funext i
      apply LinearMap.ext
      intro v
      simp }
  have hi : Function.Injective A := by
    intro a b h
    apply hg
    apply LinearMap.ext
    intro v
    apply hl
    funext i
    exact congrArg (fun e : V →ₗ[E] E => e v) (congrFun h i)
  obtain ⟨G,hG⟩ := LinearMap.exists_leftInverse_of_injective A (LinearMap.ker_eq_bot.mpr hi)
  let C : (z82 s → E) →ₗ[E] (Fin s → (V →ₗ[E] E)) := {
    toFun z i := ∑ j, z (i,j) • f j
    map_add' := by
      intro x y
      funext i
      simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      funext i
      simp [Finset.smul_sum,mul_smul] }
  refine ⟨G.comp C, ?_⟩
  intro z b hb
  have he : C z = A b := by
    funext i
    apply LinearMap.ext
    intro v
    change (∑ j, z (i,j) • f j) v = l (g b v) i
    rw [hb,LinearMap.sum_apply]
    rfl
  rw [LinearMap.comp_apply,he]
  exact LinearMap.congr_fun hG b
def z759 {d r s : ℕ} {M E B : Type} [Field E] [Algebra (z1 d) E]
    [AddCommGroup M] [Module (z1 d) M] [CommRing B] [Algebra E B]
    (π : z13 d s →ₗ[z1 d] M) (g : B →ₐ[E] Module.End E (z209 d M E))
    (b : z2 r →* Bˣ) (a : z2 r) (t : Fin s → z13 d s) : Prop :=
  ∀ (v : z209 d M E) i, z288 π (g (b a) v) i =
    ∑ j, z261 (E := E) t (i,j) * z288 π v j
theorem pSee {d r s : ℕ} {M E B : Type} [Field E] [Algebra (z1 d) E]
    [AddCommGroup M] [Module (z1 d) M] [CommRing B] [Algebra E B]
    (π : z13 d s →ₗ[z1 d] M) (g : B →ₐ[E] Module.End E (z209 d M E))
    (b : z2 r →* Bˣ) (T : z2 r →* (M ≃ₗ[z1 d] M))
    (hg : ∀ a, g (b a) = z264 (E := E) T a)
    (a : z2 r) (t : Fin s → z13 d s)
    (ht : ∀ i, π (t i) = T a (π (Pi.single i 1))) :
    z759 π g b a t := by
  intro v i
  rw [hg]
  change v (T a (π (Pi.single i 1))) = _
  rw [← ht,z348,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Algebra.smul_def]
  rfl
theorem z654 {d r s L : ℕ} {M : Type} [AddCommGroup M]
    [Module (z1 d) M] {π : z13 d s →ₗ[z1 d] M}
    {T : z2 r →* (M ≃ₗ[z1 d] M)}
    {t : z55 r → Module.End (z1 d) (z13 d s)}
    (hp : z142 T L π t) (i : z55 r) (k : ℕ) (j : Fin s) :
    ∃ x, π x = T (z48 i ^ k) (π (Pi.single j 1)) ∧ z77 (k*L) x := by
  induction k with
  | zero =>
    refine ⟨Pi.single j 1,by rw [pow_zero,map_one]; rfl,?_⟩
    intro a
    simp only [Pi.single_apply]
    split <;> simp
  | succ k ih =>
    obtain ⟨x,hx,hd⟩ := ih
    refine ⟨t i x,?_,?_⟩
    · rw [hp.2.2,hx,pow_succ',map_mul]
      rfl
    · rw [Nat.succ_mul]
      exact hp.2.1 i _ _ hd
def z274 {d r s : ℕ} {B E : Type} [Field E] [Algebra (z1 d) E]
    [CommRing B] [Algebra ℚ B] [Algebra E B]
    (b : z2 r →* Bˣ) (F : (z82 s → E) →ₗ[E] B) (L : ℕ) : Prop :=
  (∀ m (u : z2 m →* z2 r) w,
    ∃ p : z82 s → z1 d, F (fun ij => algebraMap (z1 d) E (p ij)) = z83 b u w) ∧
  (∀ (i : z55 r) k, ∃ p : z82 s → z1 d,
    F (fun ij => algebraMap (z1 d) E (p ij)) = (b (z48 i) : B)^k ∧
    ∀ j, (p j).totalDegree ≤ k*L)
set_option maxHeartbeats 1400000 in
theorem pSnap {d r s L : ℕ} {M E B : Type} [Field E] [Algebra ℚ E]
    [Algebra (z1 d) E] [IsScalarTower ℚ (z1 d) E]
    [AddCommGroup M] [Module (z1 d) M] [CommRing B] [Algebra ℚ B] [Algebra E B]
    [IsScalarTower ℚ E B]
    {π : z13 d s →ₗ[z1 d] M} (g : B →ₐ[E] Module.End E (z209 d M E))
    (b : z2 r →* Bˣ) {T : z2 r →* (M ≃ₗ[z1 d] M)}
    {t : z55 r → Module.End (z1 d) (z13 d s)}
    (hp : z142 T L π t) (hi : Function.Injective g)
    (hg : ∀ a, g (b a) = z264 (E := E) T a) :
    ∃ F : (z82 s → E) →ₗ[E] B, z274 (d := d) b F L := by
  obtain ⟨F,hF⟩ := z723 g hi (z288 π) (z254 π hp.1)
  refine ⟨F,?_,?_⟩
  · intro m u w
    induction w using MonoidAlgebra.induction_on with
    | of a =>
      choose c hc using fun i : Fin s => hp.1 (T (u a) (π (Pi.single i 1)))
      refine ⟨fun ij => c ij.1 ij.2,?_⟩
      change _ = z83 b u (z69 a)
      rw [z198]
      exact hF (z261 c) _ (pSee π g b T hg (u a) c hc)
    | add x y hx hy =>
      obtain ⟨p,hp⟩ := hx
      obtain ⟨q,hq⟩ := hy
      refine ⟨p+q,?_⟩
      have he : (fun ij => algebraMap (z1 d) E ((p+q) ij)) =
          (fun ij => algebraMap (z1 d) E (p ij)) +
          (fun ij => algebraMap (z1 d) E (q ij)) := by
        funext ij
        simp
      rw [he,map_add,hp,hq,map_add]
    | smul c x hx =>
      obtain ⟨p,hp⟩ := hx
      refine ⟨c • p,?_⟩
      have he : (fun ij => algebraMap (z1 d) E ((c • p) ij)) =
          c • (fun ij => algebraMap (z1 d) E (p ij)) := by
        funext ij
        exact map_smul (IsScalarTower.toAlgHom ℚ (z1 d) E) c (p ij)
      rw [he]
      change F.restrictScalars ℚ (c • _) = _
      rw [map_smul]
      change c • F (fun ij => algebraMap (z1 d) E (p ij)) = _
      rw [hp,map_smul]
  · intro i k
    choose c hc hd using z654 hp i k
    refine ⟨fun ij => c ij.1 ij.2,?_,fun ij => hd ij.1 ij.2⟩
    have he := hF (z261 c) _ (pSee π g b T hg (z48 i ^ k) c hc)
    rw [map_pow, Units.val_pow_eq_pow_val] at he
    exact he
set_option maxHeartbeats 900000 in
theorem z474 {d r s : ℕ} {M E B : Type} [Field E] [Algebra ℚ E]
    [Algebra (z1 d) E] [IsScalarTower ℚ (z1 d) E]
    [AddCommGroup M] [Module ℚ M] [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    [CommRing B] [Algebra ℚ B] [Algebra E B] [IsScalarTower ℚ E B]
    (he : Function.Injective (algebraMap (z1 d) E))
    {π : z13 d s →ₗ[z1 d] M} (g : B →ₐ[E] Module.End E (z209 d M E))
    (b : z2 r →* Bˣ) (T : z2 r →* (M ≃ₗ[z1 d] M))
    (hp : Function.Surjective π) (hf : z290 (d := d) M)
    (hg : ∀ a, g (b a) = z264 (E := E) T a) :
    ∀ m (u : z2 m →* z2 r) w, z83 b u w = 0 → z39 T u w = 0 := by
  intro m u w hw
  apply LinearMap.ext
  intro x
  apply z463 he π hp hf
  intro v
  have ht : v (z39 T u w x) = g (z83 b u w) v x := by
    clear hw
    induction w using MonoidAlgebra.induction_on with
    | of a =>
      change v (z39 T u (z69 a) x) = g (z83 b u (z69 a)) v x
      rw [z111,z198,hg]
      rfl
    | add a b ha hb =>
      simp only [map_add,LinearMap.add_apply,ha,hb]
    | smul c a ha =>
      change v.restrictScalars ℚ (z39 T u (c • a) x) =
        g.restrictScalars ℚ (z83 b u (c • a)) v x
      simp only [map_smul,LinearMap.smul_apply]
      exact congrArg (c • ·) ha
  rw [ht,hw,map_zero]
  rfl
def pBox (d s k : ℕ) : Submodule ℚ (z82 s → z1 d) where
  carrier := {p | ∀ i (m : Fin d →₀ ℕ), (∃ j, k < m j) → MvPolynomial.coeff m (p i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq i m hm
    simp only [Pi.add_apply,MvPolynomial.coeff_add,hp i m hm,hq i m hm,add_zero]
  smul_mem' := by
    intro c p hp i m hm
    simp [MvPolynomial.coeff_smul,hp i m hm]
def pExp {d k : ℕ} (m : Fin d → Fin (k+1)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (m i).val)
def pRead (d s k : ℕ) : pBox d s k →ₗ[ℚ] (z82 s × (Fin d → Fin (k+1)) → ℚ) where
  toFun p i := MvPolynomial.coeff (pExp i.2) (p.val i.1)
  map_add' p q := by funext i; simp
  map_smul' c p := by funext i; simp [MvPolynomial.coeff_smul]
theorem z409 (d s k : ℕ) : Function.Injective (pRead d s k) := by
  classical
  intro p q h
  apply Subtype.ext
  funext i
  ext m
  by_cases he : ∃ j, k < m j
  · rw [p.property i m he,q.property i m he]
  push Not at he
  let v : Fin d → Fin (k+1) := fun j => ⟨m j,Nat.lt_succ_of_le (he j)⟩
  have hv : pExp v = m := by
    apply Finsupp.equivFunOnFinite.injective
    rw [pExp,Equiv.apply_symm_apply]
    rfl
  rw [← hv]
  exact congrFun h (i,v)
theorem pInBox {d s k : ℕ} (p : z82 s → z1 d)
    (h : ∀ i, (p i).totalDegree ≤ k) : p ∈ pBox d s k := by
  rintro i m ⟨j,hj⟩
  by_contra hn
  have hm := MvPolynomial.mem_support_iff.mpr hn
  have hd : m j ≤ (p i).degreeOf j := MvPolynomial.le_degreeOf_of_mem_support j hm
  exact (not_le_of_gt hj) (hd.trans ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (h i)))
def z415 {d s : ℕ} {E : Type} [Field E] [Algebra ℚ E]
    [Algebra (z1 d) E] [IsScalarTower ℚ (z1 d) E] :
    (z82 s → z1 d) →ₗ[ℚ] (z82 s → E) where
  toFun p i := algebraMap (z1 d) E (p i)
  map_add' p q := by funext i; simp
  map_smul' c p := by
    funext i
    exact map_smul (IsScalarTower.toAlgHom ℚ (z1 d) E) c (p i)
theorem z469 {d s L r : ℕ} {B E : Type}
    [Field E] [Algebra ℚ E] [Algebra (z1 d) E] [IsScalarTower ℚ (z1 d) E]
    [CommRing B] [Algebra ℚ B] [Algebra E B] [IsScalarTower ℚ E B]
    (b : z2 r →* Bˣ) (F : (z82 s → E) →ₗ[E] B)
    (hs : z274 (d := d) b F L) (h : ℕ) :
    ∃ W : Submodule ℚ B, Module.Finite ℚ W ∧ Module.finrank ℚ W ≤ s^2*(1+h*L)^d ∧
      ∀ i, ∀ k ≤ h, z59 b i ^ k ∈ W ∧ z130 b i ^ k ∈ W := by
  let k := h*L
  let g := ((F.restrictScalars ℚ).comp (z415 (d := d))).comp (pBox d s k).subtype
  let _ : Module.Finite ℚ (pBox d s k) := Module.Finite.of_injective _ (z409 d s k)
  have hm (i : z55 r) (a : ℕ) (ha : a ≤ h) : (b (z48 i) : B)^a ∈ LinearMap.range g := by
    obtain ⟨p,hp,hd⟩ := hs.2 i a
    exact ⟨⟨p,pInBox _ fun j => (hd j).trans (Nat.mul_le_mul_right L ha)⟩,hp⟩
  refine ⟨LinearMap.range g, inferInstance, ?_, ?_⟩
  · apply (LinearMap.finrank_range_le g).trans
    apply (LinearMap.finrank_le_finrank_of_injective (z409 d s k)).trans
    simp [z82,k,sq, Nat.add_comm]
  · intro i a ha
    refine ⟨hm (i,true) a ha, ?_⟩
    simpa [z48,z130] using hm (i,false) a ha
def z186 : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℚ E] (j : z43 →ₐ[ℚ] E) (x : E),
    (∀ δ : Derivation ℚ E E, δ x = 0) → ∃ y, j y = x
theorem pPull {m : ℕ} {E : Type} [Field E] [Algebra ℚ E]
    (H : z186) (j : z43 →ₐ[ℚ] E) (σ : z94 m →ₐ[ℚ] E)
    (hd : ∀ x, ∀ δ : Derivation ℚ E E, δ (σ x) = 0) :
    ∃ χ : z199 m, ∀ x, j (χ x) = σ x := by
  choose f hf using fun x => H E j (σ x) (hd x)
  have hj : Function.Injective j := j.injective
  let χ : z199 m := {
    toFun := f
    map_add' := by intro a b; apply hj; rw [map_add,hf,hf,hf,map_add]
    map_mul' := by intro a b; apply hj; rw [map_mul,hf,hf,hf,map_mul]
    map_zero' := by apply hj; rw [hf,map_zero,map_zero]
    map_one' := by apply hj; rw [hf,map_one,map_one]
    commutes' := by
      intro c
      apply hj
      rw [hf,σ.commutes,j.commutes] }
  exact ⟨χ,hf⟩
theorem z539 {d r s L : ℕ} {B E : Type}
    [Field E] [Algebra ℚ E] [Algebra (z1 d) E]
    [CommRing B] [Algebra ℚ B] [Algebra E B] [IsScalarTower ℚ E B]
    (H : z186) (j : MvPolynomial (Fin d) z43 →+* E) (hj : Function.Injective j)
    (he : ∀ c : z1 d, algebraMap (z1 d) E c = j (MvPolynomial.map (algebraMap ℚ z43) c))
    (c : z43 →ₐ[ℚ] E) (hc : ∀ y, c y = j (MvPolynomial.C y))
    (b : z2 r →* Bˣ) (F : (z82 s → E) →ₗ[E] B)
    (hs : z274 (d := d) b F L)
    (σ : B →ₐ[E] E) (m : ℕ) (u : z2 m →* z2 r) :
    z310 ((σ.restrictScalars ℚ).comp (z83 b u)) (s^2+1) := by
  intro hd
  obtain ⟨χ,hχ⟩ := pPull H c _ hd
  let L' : (z82 s → z1 d) →ₗ[z1 d] E := {
    toFun t := σ (F (fun i => algebraMap (z1 d) E (t i)))
    map_add' := by
      intro x y
      have h : (fun i => algebraMap (z1 d) E ((x+y) i)) =
          (fun i => algebraMap (z1 d) E (x i)) +
          (fun i => algebraMap (z1 d) E (y i)) := by
        funext i
        simp
      rw [h,map_add,map_add]
    map_smul' := by
      intro a x
      have h : (fun i => algebraMap (z1 d) E ((a • x) i)) =
          algebraMap (z1 d) E a • (fun i => algebraMap (z1 d) E (x i)) := by
        funext i
        simp
      rw [h,map_smul,map_smul,smul_eq_mul,Algebra.smul_def]
      rfl }
  have hx (w : z94 m) : ∃ t, L' t = j (MvPolynomial.C (χ w)) := by
    obtain ⟨t,ht⟩ := hs.1 m u w
    refine ⟨t,?_⟩
    rw [← hc,hχ]
    exact congrArg σ ht
  obtain ⟨hf,hb⟩ := z464 j hj he L' χ hx
  refine ⟨χ,hf,hb.trans (by simp [z82,sq]),?_⟩
  intro w hw
  rw [← hχ,hw,map_zero]
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem z568 {d r s L : ℕ} {M E : Type}
    [Field E] [Algebra ℚ E] [IsAlgClosed E]
    [Algebra (z1 d) E] [IsScalarTower ℚ (z1 d) E]
    [AddCommGroup M] [Module ℚ M] [Module (z1 d) M] [IsScalarTower ℚ (z1 d) M]
    (H : z186) (j : MvPolynomial (Fin d) z43 →+* E) (hj : Function.Injective j)
    (he : ∀ c : z1 d, algebraMap (z1 d) E c = j (MvPolynomial.map (algebraMap ℚ z43) c))
    (c : z43 →ₐ[ℚ] E) (hc : ∀ y, c y = j (MvPolynomial.C y))
    {T : z2 r →* (M ≃ₗ[z1 d] M)}
    {π : z13 d s →ₗ[z1 d] M}
    {t : z55 r → Module.End (z1 d) (z13 d s)}
    (hp : z142 T L π t) (hf : z290 (d := d) M) :
    z405 T (s^2+1) (s^2 * (1 + (s^2+1)*L)^d) := by
  classical
  have hi : Function.Injective (algebraMap (z1 d) E) := by
    intro x y h
    rw [he,he] at h
    exact MvPolynomial.map_injective (algebraMap ℚ z43) (algebraMap ℚ z43).injective (hj h)
  let _ : Module.Finite E (z209 d M E) :=
    Module.Finite.of_injective _ (z254 (E := E) π hp.1)
  have hdim : Module.finrank E (z209 d M E) ≤ s := by
    simpa [Module.finrank_pi] using
      LinearMap.finrank_le_finrank_of_injective (z254 (E := E) π hp.1)
  obtain ⟨B,_,_,_,_,b,g,hg,ha⟩ := z416 (z264 (E := E) T)
  let _ : Module.Finite E B := Module.Finite.of_injective g.toLinearMap hg
  have hd : Module.finrank E B ≤ s^2+1 := by
    apply (LinearMap.finrank_le_finrank_of_injective
      (show Function.Injective g.toLinearMap from hg)).trans
    rw [Module.finrank_linearMap,sq]
    exact (Nat.mul_le_mul hdim hdim).trans (Nat.le_succ _)
  obtain ⟨F,hs⟩ := pSnap g b hp hg ha
  obtain ⟨W,hw,hb,hk⟩ := z469 b F hs (s^2+1)
  exact ⟨B, inferInstance, inferInstance, b, W, hw, hb, hk,
    z474 hi g b T hp.1 hf ha, z489 b hd (z539 H j hj he c hc b F hs)⟩
theorem pGetE (d : ℕ) :
    ∃ (E : Type) (_ : Field E) (_ : IsAlgClosed E)
      (j : MvPolynomial (Fin d) z43 →+* E), Function.Injective j := by
  let A := MvPolynomial (Fin d) z43
  let K := FractionRing A
  let E := AlgebraicClosure K
  let j : A →+* E := (algebraMap K E).comp (algebraMap A K)
  exact ⟨E,inferInstance,inferInstance,j,
    (algebraMap K E).injective.comp (IsFractionRing.injective A K)⟩
set_option maxHeartbeats 1800000 in
theorem z540 (H : z186) : z295 := by
  intro d s L r M _ _ _ _ T π t hp hf
  obtain ⟨E,_,_,j,hj⟩ := pGetE d
  let f : z1 d →+* E := j.comp (MvPolynomial.map (algebraMap ℚ z43))
  let _ : Algebra (z1 d) E := f.toAlgebra
  let _ : Algebra ℚ E := (f.comp (algebraMap ℚ (z1 d))).toAlgebra
  let _ : IsScalarTower ℚ (z1 d) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let c : z43 →ₐ[ℚ] E := {
    toRingHom := j.comp MvPolynomial.C
    commutes' := by
      intro z
      change j (MvPolynomial.C (algebraMap ℚ z43 z)) =
        j (MvPolynomial.map (algebraMap ℚ z43) (MvPolynomial.C z))
      rw [MvPolynomial.map_C] }
  exact z568 H j hj (fun _ => rfl) c (fun _ => rfl) hp hf
theorem z526 (H : z186) : z123 :=
  pOfTF (z553 (z540 H))
section
open Polynomial
structure z57 {E : Type} [Field E] [Algebra ℚ E] (D : Set (E × E)) : Prop where
  rat : ∀ (a : ℚ), (algebraMap ℚ E a, 0) ∈ D
  sub : ∀ {a b c d}, (a,b) ∈ D → (c,d) ∈ D → (a-c,b-d) ∈ D
  mul : ∀ {a b c d}, (a,b) ∈ D → (c,d) ∈ D → (a*c,b*c+a*d) ∈ D
  ker : ∀ {a}, (0,a) ∈ D → a = 0
def z46 {E : Type} [Field E] (D : Set (E × E)) (p q : Polynomial E) : Prop :=
  ∀ n, (p.coeff n,q.coeff n) ∈ D
def z459 {E : Type} [Field E] (D : Set (E × E)) (y t : E) : Prop :=
  ∀ p q : Polynomial E, z46 D p q → eval y p = 0 →
    eval y q + eval y (derivative p) * t = 0
def pNext {E : Type} [Field E] (D : Set (E × E)) (y t : E) : Set (E × E) :=
  {a | ∃ p q : Polynomial E, z46 D p q ∧ eval y p = a.1 ∧
    eval y q + eval y (derivative p) * t = a.2}
variable {E : Type} [Field E] [Algebra ℚ E] {D : Set (E × E)}
theorem z325 (h : z57 D) : ((0:E),0) ∈ D := by
  simpa using (h.rat 0)
theorem pGone (h : z57 D) : ((1:E),0) ∈ D := by
  simpa using (h.rat 1)
theorem pGadd (h : z57 D) {a b c d} (ha : (a,b) ∈ D) (hc : (c,d) ∈ D) :
    (a+c,b+d) ∈ D := by
  simpa using h.sub ha (h.sub (z325 h) hc)
theorem pGsum (h : z57 D) {ι : Type} (I : Finset ι) (x y : ι → E)
    (hI : ∀ i ∈ I, (x i, y i) ∈ D) : ((∑ i ∈ I, x i), ∑ i ∈ I, y i) ∈ D := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using z325 h
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact pGadd h (hI _ (Finset.mem_insert_self _ _)) (ih fun j hj => hI j (Finset.mem_insert_of_mem hj))
theorem pGC (h : z57 D) {a b} (ha : (a,b) ∈ D) :
    z46 D (C a) (C b) := by
  intro n
  rw [coeff_C,coeff_C]
  split
  · exact ha
  · exact z325 h
theorem pGX (h : z57 D) (n : ℕ) : z46 D (X^n) 0 := by
  intro k
  rw [coeff_X_pow,coeff_zero]
  split
  · exact pGone h
  · exact z325 h
theorem pGMul (h : z57 D) {p q u v} (ha : z46 D p q) (hb : z46 D u v) :
    z46 D (p*u) (q*u+p*v) := by
  intro k
  rw [coeff_add,coeff_mul,coeff_mul,coeff_mul,← Finset.sum_add_distrib]
  exact pGsum h _ _ _ (fun i _ => h.mul (ha i.1) (hb i.2))
theorem pGSub (h : z57 D) {p q u v} (ha : z46 D p q) (hb : z46 D u v) :
    z46 D (p-u) (q-v) := by
  intro k
  rw [coeff_sub,coeff_sub]
  exact h.sub (ha k) (hb k)
theorem pGDiff (h : z57 D) {p q} (ha : z46 D p q) :
    z46 D (derivative p) (derivative q) := by
  intro k
  rw [coeff_derivative,coeff_derivative]
  have hn : (((k+1 : ℕ) : E),0) ∈ D := by
    have e := h.rat ((k+1 : ℕ) : ℚ)
    rw [map_natCast] at e
    exact e
  simpa [mul_comm] using h.mul (ha (k+1)) hn
theorem z417 (h : z57 D) (y t : E) : D ⊆ pNext D y t := by
  rintro ⟨a,b⟩ ha
  exact ⟨C a,C b,pGC h ha,by simp,by simp⟩
theorem z429 (h : z57 D) (y t : E) : (y,t) ∈ pNext D y t := by
  exact ⟨X,0,by simpa using pGX h 1,by simp,by simp⟩
theorem z335 (h : z57 D) {y t : E} (ht : z459 D y t) :
    z57 (pNext D y t) := by
  constructor
  · intro c
    exact z417 h y t (h.rat c)
  · rintro a b c d ⟨p,q,hp,h1,h2⟩ ⟨u,v,hu,h3,h4⟩
    change eval y p = a at h1
    change eval y q + _ = b at h2
    change eval y u = c at h3
    change eval y v + _ = d at h4
    subst a b c d
    refine ⟨_,_,pGSub h hp hu,by simp,?_⟩
    simp only [map_sub,eval_sub]
    ring
  · rintro a b c d ⟨p,q,hp,h1,h2⟩ ⟨u,v,hu,h3,h4⟩
    change eval y p = a at h1
    change eval y q + _ = b at h2
    change eval y u = c at h3
    change eval y v + _ = d at h4
    subst a b c d
    refine ⟨_,_,pGMul h hp hu,by simp,?_⟩
    simp only [derivative_mul,eval_add,eval_mul]
    ring
  · rintro a ⟨p,q,hp,h1,h2⟩
    exact h2.symm.trans (ht p q hp h1)
theorem z284 (h : z57 D) (y : E) (t : E) (p q : Polynomial E)
    (ha : z46 D p q) (hb : eval y q + eval y (derivative p)*t ≠ 0) : p ≠ 0 := by
  rintro rfl
  have hq : q = 0 := by
    ext n
    rw [coeff_zero]
    exact h.ker (by simpa using ha n)
  simp [hq] at hb
omit [Algebra ℚ E] in
theorem z387 {p q : Polynomial E} (hn : 0 < p.natDegree)
    (hd : p.natDegree = q.natDegree)
    (hl : p.leadingCoeff = q.leadingCoeff) : (p-q).natDegree < p.natDegree := by
  have hle := natDegree_sub_le p q
  rw [← hd,max_self] at hle
  rcases lt_or_eq_of_le hle with hlt | he
  · exact hlt
  have hne : p-q ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at he
    omega
  exfalso
  apply (leadingCoeff_ne_zero.mpr hne)
  change (p-q).coeff (p-q).natDegree = 0
  rw [he,coeff_sub]
  apply sub_eq_zero.mpr
  calc
    _ = q.coeff q.natDegree := hl
    _ = _ := by rw [hd]
theorem pPickT (h : z57 D) (y : E) : ∃ t : E, z459 D y t := by
  classical
  let P (n : ℕ) := ∃ p q : Polynomial E, z46 D p q ∧ eval y p = 0 ∧
    p ≠ 0 ∧ p.natDegree = n
  by_cases e : ∃ n, P n
  case neg =>
    refine ⟨0,?_⟩
    intro p q hp hpy
    by_contra hn
    exact e ⟨_,p,q,hp,hpy,z284 h y 0 p q hp hn,rfl⟩
  obtain ⟨p,q,hp,hpy,hpn,hdeg⟩ := Nat.find_spec e
  have hpos : p.natDegree ≠ 0 := by
    intro he
    have hc := eq_C_of_natDegree_eq_zero he
    rw [hc,eval_C] at hpy
    exact hpn (hc.trans (by rw [hpy,map_zero]))
  have hd : eval y (derivative p) ≠ 0 := by
    intro hz
    have hn : derivative p ≠ 0 := by
      intro he
      have hconst := z300 p he
      exact hpos (by rw [hconst,natDegree_C])
    have hl : (derivative p).natDegree < Nat.find e := by
      rw [← hdeg]
      exact natDegree_derivative_lt hpos
    exact Nat.find_min e hl ⟨_,_,pGDiff h hp,hz,hn,rfl⟩
  let t := -eval y q / eval y (derivative p)
  have ht : eval y q + eval y (derivative p)*t = 0 := by
    unfold t
    rw [mul_div_cancel₀ _ hd,add_neg_cancel]
  refine ⟨t,?_⟩
  let Q (n : ℕ) := ∃ u v : Polynomial E, z46 D u v ∧ eval y u = 0 ∧
    eval y v + eval y (derivative u)*t ≠ 0 ∧ u.natDegree = n
  suffices ¬ ∃ n, Q n by
    intro u v hu huy
    by_contra hne
    exact this ⟨_,u,v,hu,huy,hne,rfl⟩
  intro ex
  obtain ⟨u,v,hu,huy,hne,huD⟩ := Nat.find_spec ex
  have hun := z284 h y t u v hu hne
  have hle : p.natDegree ≤ u.natDegree := by
    rw [hdeg]
    exact Nat.find_min' e ⟨u,v,hu,huy,hun,rfl⟩
  let n := u.natDegree-p.natDegree
  let a := p.leadingCoeff
  let b := q.coeff p.natDegree
  let c := u.leadingCoeff
  let d := v.coeff u.natDegree
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hpn
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hun
  have hpair : z46 D (C a * u - C c * (p * X^n))
      (C b*u + C a*v - (C d*(p*X^n) + C c*(q*X^n + p*0))) :=
    pGSub h (pGMul h (pGC h (hp p.natDegree)) hu)
      (pGMul h (pGC h (hu u.natDegree)) (pGMul h hp (pGX h n)))
  have hdeg' : (C a * u - C c * (p * X^n)).natDegree < Nat.find ex := by
    rw [← huD]
    have hl : (C a * u).natDegree = u.natDegree := natDegree_C_mul ha
    rw [← hl]
    apply z387
    · rw [hl]
      omega
    · rw [hl,natDegree_C_mul hc,natDegree_mul_X_pow n hpn]
      unfold n
      omega
    · rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,leadingCoeff_C,
        leadingCoeff_mul_X_pow]
      exact mul_comm _ _
  apply Nat.find_min ex hdeg'
  refine ⟨_,_,hpair,by simp [hpy,huy],?_,rfl⟩
  simp only [map_sub,derivative_mul,derivative_C,eval_sub,eval_mul,eval_add,eval_C,
    hpy,huy,zero_mul,mul_zero,add_zero,zero_add]
  have hh : eval y q = -(eval y (derivative p)*t) := eq_neg_of_add_eq_zero_left ht
  convert mul_ne_zero ha hne using 1
  rw [hh]
  ring
theorem pZorn (h : z57 D) :
    ∃ P : Set (E × E), D ⊆ P ∧ z57 P ∧ ∀ y, ∃ z, (y,z) ∈ P := by
  classical
  let S := {P : Set (E × E) | z57 P}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ u ∈ S, ∀ s ∈ c, s ⊆ u := by
    intro c hc hl hne
    refine ⟨⋃₀ c,?_,fun _ hs => Set.subset_sUnion_of_mem hs⟩
    have both {x y : E × E} (hx : x ∈ ⋃₀ c) (hy : y ∈ ⋃₀ c) :
        ∃ P ∈ c, x ∈ P ∧ y ∈ P := by
      obtain ⟨P,hP,hx⟩ := Set.mem_sUnion.mp hx
      obtain ⟨Q,hQ,hy⟩ := Set.mem_sUnion.mp hy
      rcases hl.total hP hQ with e | e
      · exact ⟨Q,hQ,e hx,hy⟩
      · exact ⟨P,hP,hx,e hy⟩
    have hh (P) (hp : P ∈ c) : z57 P := hc hp
    constructor
    · intro a
      obtain ⟨P,hP⟩ := hne
      exact Set.mem_sUnion.mpr ⟨P,hP,(hh P hP).rat a⟩
    · intro a b d e hx hy
      obtain ⟨P,hP,hx,hy⟩ := both hx hy
      exact Set.mem_sUnion.mpr ⟨P,hP,(hh P hP).sub hx hy⟩
    · intro a b d e hx hy
      obtain ⟨P,hP,hx,hy⟩ := both hx hy
      exact Set.mem_sUnion.mpr ⟨P,hP,(hh P hP).mul hx hy⟩
    · intro a ha
      obtain ⟨P,hP,hx⟩ := Set.mem_sUnion.mp ha
      exact (hh P hP).ker hx
  obtain ⟨P,hP,hmax⟩ := zorn_subset_nonempty S hchain D h
  have hp : z57 P := hmax.1
  refine ⟨P,hP,hp,?_⟩
  intro y
  obtain ⟨z,hz⟩ := pPickT hp y
  exact ⟨z,hmax.2 (z335 hp hz) (z417 hp y z) (z429 hp y z)⟩
theorem pToDer (h : z57 D) (hd : ∀ y, ∃ z, (y,z) ∈ D) :
    ∃ δ : Derivation ℚ E E, ∀ x y, (x,y) ∈ D → δ x = y := by
  choose f hf using hd
  have he (x y) (hy : (x,y) ∈ D) : f x = y := by
    apply sub_eq_zero.mp
    exact h.ker (by simpa only [sub_self] using h.sub (hf x) hy)
  have hmul (x y) : f (x*y) = f x*y + x*f y := he _ _ (h.mul (hf x) (hf y))
  let l : E →ₗ[ℚ] E := {
    toFun := f
    map_add' := fun x y => he _ _ (pGadd h (hf x) (hf y))
    map_smul' := by
      intro a x
      change f (a • x) = a • f x
      rw [Algebra.smul_def,hmul,he _ _ (h.rat a),zero_mul,zero_add,Algebra.smul_def] }
  let δ : Derivation ℚ E E := {
    toLinearMap := l
    map_one_eq_zero' := he _ _ (pGone h)
    leibniz' := by
      intro a b
      change f (a*b) = a * f b + b * f a
      rw [hmul]
      ring }
  exact ⟨δ,he⟩
theorem z515 {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K] (j : K →ₐ[ℚ] E)
    (x : E) (p : Polynomial K) (hp : p ≠ 0)
    (he : eval x (p.map j.toRingHom) = 0) : ∃ a, j a = x := by
  classical
  by_cases h : p.natDegree = 0
  · have hc := eq_C_of_natDegree_eq_zero h
    rw [hc,map_C,eval_C] at he
    have hz : p.coeff 0 = 0 := j.injective (by rw [map_zero]; exact he)
    exact (hp (by rw [hc,hz,map_zero])).elim
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree hp]
    simpa using h)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ha
  rw [hq,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,eval_mul,eval_sub,eval_X,
    eval_C] at he
  rcases mul_eq_zero.mp he with e | e
  · exact ⟨a,(sub_eq_zero.mp e).symm⟩
  · have hqn : q ≠ 0 := by rintro rfl; simp at hq; contradiction
    exact z515 j x q hqn e
termination_by p.natDegree
decreasing_by
  rw [hq,natDegree_mul (X_sub_C_ne_zero a) hqn,natDegree_X_sub_C]
  omega
theorem z470 : z186 := by
  classical
  intro E _ _ j x hx
  by_contra hn
  let G : Set (E × E) := {p | (∃ a, j a = p.1) ∧ p.2 = 0}
  have hg : z57 G := by
    constructor
    · intro c
      exact ⟨⟨_,j.commutes c⟩,rfl⟩
    · rintro a b c d ⟨⟨u,hu⟩,hb⟩ ⟨⟨v,hv⟩,hd⟩
      exact ⟨⟨u-v,by rw [map_sub,hu,hv]⟩,by change b-d = 0; exact sub_eq_zero.mpr (hb.trans hd.symm)⟩
    · rintro a b c d ⟨⟨u,hu⟩,hb⟩ ⟨⟨v,hv⟩,hd⟩
      change b = 0 at hb
      change d = 0 at hd
      exact ⟨⟨u*v,by rw [map_mul,hu,hv]⟩,by simp [hb,hd]⟩
    · intro a h
      exact h.2
  have hv : z459 G x 1 := by
    intro p q hp hpx
    by_contra he
    have hne := z284 hg x 1 p q hp he
    choose a ha using fun n => (hp n).1
    let f : Polynomial z43 := ∑ n ∈ p.support, monomial n (a n)
    have hf : f.map j.toRingHom = p := by
      ext n
      rw [coeff_map]
      unfold f
      have hs (S : Finset ℕ) :
          (∑ k ∈ S, monomial k (a k)).coeff n = ∑ k ∈ S, (monomial k (a k)).coeff n := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert k S h ih => rw [Finset.sum_insert h,Finset.sum_insert h,coeff_add,ih]
      rw [hs]
      by_cases h : n ∈ p.support
      · rw [Finset.sum_eq_single_of_mem n h,coeff_monomial,if_pos rfl]
        · exact ha n
        · intro k _ hk
          simp [coeff_monomial,hk]
      · rw [Finset.sum_eq_zero,map_zero]
        · exact (notMem_support_iff.mp h).symm
        · intro k hk
          have hkn : k ≠ n := by rintro rfl; contradiction
          simp [coeff_monomial,hkn]
    have hfn : f ≠ 0 := by
      intro h
      rw [h,Polynomial.map_zero] at hf
      exact hne hf.symm
    exact hn (z515 j x f hfn (by rwa [hf]))
  obtain ⟨D,hD,hh,hd⟩ := pZorn (z335 hg hv)
  obtain ⟨δ,hδ⟩ := pToDer hh hd
  exact zero_ne_one ((hx δ).symm.trans (hδ x 1 (hD (z429 hg x 1))))
end
theorem z490 : z123 := by
  exact z526 z470
open scoped Pointwise
section
variable {A V : Type} [CommRing A] [Algebra ℚ A] [AddCommGroup V] [Module ℚ V]
  {d : ℕ}
def z71 (U : Submodule ℚ A) (f : A →ₗ[ℚ] V)
    (y : Fin d → A) (n : ℕ) : (Fin d → ↥(U ^ n : Submodule ℚ A)) →ₗ[ℚ] V where
  toFun z := f (∑ i, y i * (z i).val)
  map_add' x z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [← Finset.smul_sum]
theorem z455 (U : Submodule ℚ A) (f : A →ₗ[ℚ] V)
    (y : Fin d → A) (n : ℕ) (i : Fin d) {x : A} (hx : x ∈ U ^ n) :
    f (y i * x) ∈ LinearMap.range (z71 U f y n) := by
  classical
  refine ⟨fun j => if j = i then ⟨x,hx⟩ else 0, ?_⟩
  change f (∑ j, y j * ((if j = i then ⟨x,hx⟩ else 0 :
    ↥(U ^ n : Submodule ℚ A)) : A)) = _
  simp [apply_ite]
theorem z220 (U : Submodule ℚ A) (f : A →ₗ[ℚ] V)
    (y y' : Fin d → A) (n : ℕ) (c : ℚ) :
    z71 U f (fun i => y i + c • y' i) n =
    z71 U f y n + c • z71 U f y' n := by
  ext z
  simp [z71, add_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
theorem z598 {ι : Type} (U : Submodule ℚ A) (n : ℕ)
    (s : Finset ι) (x : ι → A) (h : ∀ i ∈ s, x i ∈ U ^ n) :
    ∏ i ∈ s, x i ∈ U ^ (s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨1,map_one _⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul,
      add_comm, pow_add]
    exact Submodule.mul_mem_mul (h a (by simp))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
theorem z626 {ι : Type} (U : Submodule ℚ A) (s : Finset ι)
    (x : ι → A) (h : ∀ i ∈ s, x i ∈ U) :
    ∏ i ∈ s, x i ∈ U ^ s.card := by
  simpa using z598 U 1 s x (by simpa using h)
theorem z577 {ι : Type} (U : Submodule ℚ A)
    (s : Finset ι) (x z : ι → A) (h : ∀ i, x i ∈ U) (hz : ∀ i, z i ∈ U)
    (f : A →ₗ[ℚ] V) (y : Fin d → A) (e : ι → Fin d)
    (he : ∀ i, x i = y (e i) + z i) :
    f (∏ i ∈ s, x i) - f (∏ i ∈ s, z i) ∈
      LinearMap.range (z71 U f y (s.card - 1)) := by
  classical
  suffices aux : ∀ t : Finset ι, t ⊆ s →
      f (∏ i ∈ s, if i ∈ t then x i else z i) - f (∏ i ∈ s, z i) ∈
        LinearMap.range (z71 U f y (s.card - 1)) by
    have ht := aux s (Finset.Subset.refl _)
    rwa [Finset.prod_congr rfl (show ∀ i ∈ s, (if i ∈ s then x i else z i) = x i
      from fun i hi => if_pos hi)] at ht
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    intro hs
    have has := hs (Finset.mem_insert_self _ _)
    have ht := ih (Finset.subset_insert _ _ |>.trans hs)
    let b (i : ι) := if i ∈ t then x i else z i
    have hb (i : ι) : b i ∈ U := by unfold b; split <;> [exact h i; exact hz i]
    have hp : (∏ i ∈ s, if i ∈ insert a t then x i else z i) =
        y (e a) * (∏ i ∈ s.erase a, b i) + ∏ i ∈ s, b i := by
      rw [← Finset.mul_prod_erase s _ has, if_pos (Finset.mem_insert_self _ _),
        ← Finset.mul_prod_erase s b has, he a, add_mul]
      have hba : b a = z a := if_neg ha
      rw [hba]
      have hh : (∏ i ∈ s.erase a, if i ∈ insert a t then x i else z i) =
          ∏ i ∈ s.erase a, b i := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        simp [b,(Finset.mem_erase.mp hi).1]
      rw [hh]
    rw [hp, map_add, add_sub_assoc]
    apply Submodule.add_mem _ _ ht
    apply z455
    rw [← Finset.card_erase_of_mem has]
    exact z626 U _ _ fun i _ => hb i
theorem z475 (U : Submodule ℚ A) (f : A →ₗ[ℚ] V)
    (t : ℕ) {y : Fin d → A} (hy : ∀ i, y i ∈ U)
    {w : A} (hw : w ∈ U) (c : Fin (t+1) → ℚ) (hc : Function.Injective c)
    (h : ∀ α : Fin d → Fin (t+1), f (w ^ (d*t)) ∉
      LinearMap.range (z71 U f (fun i => y i + c (α i) • w) (d*t-1)))
    (W : Submodule ℚ V) [Module.Finite ℚ W] (hW : ∀ x ∈ U ^ (d*t), f x ∈ W) :
    (t+1)^d ≤ Module.finrank ℚ W := by
  classical
  let I := Fin d → Fin (t+1)
  let J := Fin d × Fin t
  let s : Finset J := Finset.univ
  have hcard : s.card = d*t := by simp [s,J]
  let a (α : I) (j : J) := c ((α j.1).succAbove j.2)
  let x (α : I) (j : J) := y j.1 + a α j • w
  have hx (α : I) (j : J) : x α j ∈ U := U.add_mem (hy _) (U.smul_mem _ hw)
  let v (α : I) : W := ⟨f (∏ j ∈ s, x α j), hW _ (by
    rw [← hcard]
    exact z626 U s _ (fun j _ => hx α j))⟩
  let P (β : I) := LinearMap.range
    (z71 U f (fun i => y i + c (β i) • w) (d*t-1))
  let w₀ := f (w ^ (d*t))
  let b (α β : I) (j : J) := a α j - c (β j.1)
  have hmod (α β : I) : (v α).val - (∏ j ∈ s, b α β j) • w₀ ∈ P β := by
    have hd := z577 U s (x α) (fun j => b α β j • w)
      (hx _) (fun j => U.smul_mem _ hw) f (fun i => y i + c (β i) • w)
      Prod.fst (by
        intro j
        change y j.1 + a α j • w = y j.1 + c (β j.1) • w + (a α j - c (β j.1)) • w
        rw [sub_smul]
        abel)
    rw [Finset.prod_smul, Finset.prod_const, hcard, map_smul] at hd
    exact hd
  have hoff (α β : I) (hne : α ≠ β) : (v α).val ∈ P β := by
    have hz : (∏ j ∈ s, b α β j) = 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi.symm
      exact Finset.prod_eq_zero (Finset.mem_univ (i,j)) (by
        change c ((α i).succAbove j) - c (β i) = 0
        rw [hj,sub_self])
    simpa only [hz,zero_smul,sub_zero] using hmod α β
  have hon (β : I) : (v β).val ∉ P β := by
    intro hv
    have hnz : (∏ j ∈ s, b β β j) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      exact fun j _ => sub_ne_zero.mpr (hc.ne (Fin.succAbove_ne _ _))
    have hm := (P β).sub_mem hv (hmod β β)
    rw [sub_sub_cancel] at hm
    apply h β
    simpa only [← mul_smul, inv_mul_cancel₀ hnz, one_smul] using
      (P β).smul_mem (∏ j ∈ s, b β β j)⁻¹ hm
  have hli : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro l hl β
    have hz := congrArg W.subtype hl
    rw [map_sum, map_zero] at hz
    simp only [map_smul, Submodule.subtype_apply] at hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β)] at hz
    have hmem : l β • (v β).val ∈ P β := by
      rw [eq_neg_of_add_eq_zero_left hz]
      exact (P β).neg_mem (Submodule.sum_mem _ fun α hα =>
        (P β).smul_mem _ (hoff _ _ (Finset.mem_erase.mp hα).1))
    by_contra hne
    apply hon β
    simpa only [← mul_smul, inv_mul_cancel₀ hne, one_smul] using
      (P β).smul_mem (l β)⁻¹ hmem
  simpa [I] using hli.fintype_card_le_finrank
theorem cbDiff (U : Submodule ℚ A) (f : A →ₗ[ℚ] V)
    (P : Submodule ℚ V) (n : ℕ) (h : ∀ z ∈ U, f (z ^ (n+1)) ∈ P)
    {x w : A} (hx : x ∈ U) (hw : w ∈ U) : f (x * w ^ n) ∈ P := by
  classical
  by_contra hn
  let v := P.mkQ (f (x * w ^ n))
  have hv : v ≠ 0 := by simpa [v,Submodule.Quotient.mk_eq_zero] using hn
  let i := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight v
  have hi : Function.Injective i := by
    intro a b hab
    exact smul_left_injective ℚ hv hab
  obtain ⟨L,hLL⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  have hL (x : ℚ) : L (i x) = x := congrArg (fun q : ℚ →ₗ[ℚ] ℚ => q x) hLL
  let g := L.comp (P.mkQ.comp f)
  have hg (z) (hz : z ∈ U) : g (z ^ (n+1)) = 0 := by
    have he : P.mkQ (f (z ^ (n+1))) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (h _ hz)
    change L (P.mkQ (f _)) = 0
    rw [he,map_zero]
  have hg1 : g (x * w ^ n) = 1 := by
    change L v = 1
    simpa [i] using hL 1
  let a (k : ℕ) := g (x ^ k * w ^ (n+1-k)) * ((n+1).choose k : ℚ)
  let p : Polynomial ℚ :=
    ∑ k ∈ Finset.range (n+2), Polynomial.C (a k) * Polynomial.X ^ k
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    have ht := hg (t • x + w) (U.add_mem (U.smul_mem _ hx) hw)
    rw [add_pow,map_sum] at ht
    rw [Polynomial.eval_zero]
    unfold p
    rw [Polynomial.eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl ?_) ht
    intro k _
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    have hnat (y : A) (m : ℕ) : y * (m : A) = m • y := by rw [nsmul_eq_mul,mul_comm]
    rw [smul_pow,smul_mul_assoc,hnat,map_nsmul,map_smul,smul_eq_mul,nsmul_eq_mul]
    unfold a
    ring
  have hcoeff (s : Finset ℕ) : (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ k).coeff 1 =
      ∑ k ∈ s, (if 1 = k then a k else 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk,Finset.sum_insert hk,Polynomial.coeff_add,ih,
        Polynomial.coeff_C_mul_X_pow]
  have hc : a 1 = 0 := by
    have he : p.coeff 1 = a 1 := by
      unfold p
      rw [hcoeff]
      simp [show 1 < n+2 by omega]
    rw [← he,hp,Polynomial.coeff_zero]
  simp [a,hg1] at hc
  linarith [(show (0:ℚ) ≤ n by positivity)]
theorem z766 (U : Submodule ℚ A) (P : Submodule ℚ V)
    (n : ℕ) (f : A →ₗ[ℚ] V) (h : ∀ z ∈ U, f (z ^ n) ∈ P) :
    ∀ x ∈ U ^ n, f x ∈ P := by
  induction n generalizing f with
  | zero =>
    intro x hx
    rw [pow_zero,Submodule.one_eq_span] at hx
    have h1 : f 1 ∈ P := by simpa using h 0 U.zero_mem
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul]
    exact P.smul_mem _ h1
  | succ n ih =>
    rw [pow_succ']
    suffices ht : U * U ^ n ≤ P.comap f from fun _ hx => ht hx
    apply Submodule.mul_le.mpr
    intro x hx y hy
    exact ih (f.comp (LinearMap.mul ℚ A x)) (fun _ hw => cbDiff U f P n h hx hw) _ hy
end
section
variable {r n : ℕ}
abbrev z34 (r : ℕ) := MonoidAlgebra ℚ (z2 r)
abbrev cbV {n : ℕ} (v : Finset (z6 n)) := ↥v → z6 n
def z63 (r : ℕ) : z2 r →* z34 r :=
  MonoidAlgebra.of ℚ (z2 r)
def cbLen (a : z2 r) := ∑ i, (a.toAdd i).natAbs
def cbU (r l : ℕ) : Submodule ℚ (z34 r) :=
  Submodule.span ℚ (z63 r '' {a | cbLen a ≤ l})
theorem z763 (r i j : ℕ) : cbU r i * cbU r j ≤ cbU r (i+j) := by
  rw [cbU,cbU,Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  refine Submodule.subset_span ⟨a*b,?_,map_mul _ _ _⟩
  change (∑ k, (a.toAdd k + b.toAdd k).natAbs) ≤ i+j
  calc
    _ ≤ ∑ k, ((a.toAdd k).natAbs + (b.toAdd k).natAbs) :=
      Finset.sum_le_sum (fun _ _ => Int.natAbs_add_le _ _)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add ha hb
theorem z499 (r l : ℕ) : (1 : z34 r) ∈ cbU r l :=
  Submodule.subset_span ⟨1,by simp [cbLen],map_one _⟩
theorem z684 (r l : ℕ) : cbU r 1 ^ l ≤ cbU r l := by
  induction l with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (z499 _ _))
  | succ l ih =>
    rw [pow_succ]
    apply le_trans _ (z763 r l 1)
    apply Submodule.mul_le.mpr
    exact fun _ hx _ hy => Submodule.mul_mem_mul (ih hx) hy
end
section
variable {A V : Type} [CommRing A] [Algebra ℚ A] [AddCommGroup V] [Module ℚ V]
  {d r : ℕ}
def z549 (F : A →ₐ[ℚ] Module.End ℚ V) (f : A →ₗ[ℚ] V)
    (hf : ∀ a b, F a (f b) = f (a*b)) :
    A →ₐ[ℚ] Module.End ℚ (LinearMap.range f) where
  toFun a := (F a).restrict (by
    rintro _ ⟨b,rfl⟩
    exact ⟨a*b,(hf _ _).symm⟩)
  map_zero' := by ext x; simp
  map_add' := by intros; ext x; simp
  map_one' := by ext x; simp
  map_mul' := by intros; ext x; simp [Module.End.mul_apply]
  commutes' := by intro; ext x; simp [Algebra.algebraMap_eq_smul_one]
def cbT (M : Type) [AddCommGroup M] [Module ℚ M] [Module (z1 d) M]
    (E : A →ₐ[ℚ] Module.End ℚ M)
    (B : z2 r →* A) (y : Fin d → A)
    (h : ∀ (c : z1 d) (z : M), c • z = E (MvPolynomial.aeval y c) z) :
    z2 r →* (M ≃ₗ[z1 d] M) where
  toFun a := {
    toFun := E (B a)
    invFun := E (B a⁻¹)
    left_inv := by
      intro x
      change (E (B a⁻¹) * E (B a)) x = _
      rw [← map_mul, ← map_mul,inv_mul_cancel,map_one,map_one]; rfl
    right_inv := by
      intro x
      change (E (B a) * E (B a⁻¹)) x = _
      rw [← map_mul, ← map_mul,mul_inv_cancel,map_one,map_one]; rfl
    map_add' := map_add _
    map_smul' := by
      intro c z
      change E (B a) (c • z) = c • E (B a) z
      rw [h,h,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,mul_comm] }
  map_one' := by ext x; change E (B 1) x = x; rw [map_one,map_one]; rfl
  map_mul' := by
    intro a b
    ext x
    change E (B (a*b)) x = E (B a) (E (B b) x)
    rw [map_mul,map_mul]; rfl
theorem z743 {M : Type} [AddCommGroup M] [Module ℚ M] [Module (z1 d) M]
    [IsScalarTower ℚ (z1 d) M]
    (g : A →ₗ[ℚ] M) (y : Fin d → A) (U : Submodule ℚ A) (n : ℕ)
    (he : ∀ (i : Fin d) (a : A), (MvPolynomial.X i : z1 d) • g a = g (y i * a))
    {s : ℕ} (v : Fin s → M)
    (hs : ∀ x ∈ U ^ n, ∃ b : Fin s → ℚ, g x = ∑ j, b j • v j)
    (w : M) (hw : w ∈ LinearMap.range (z71 U g y n)) :
    ∃ c : Fin s → z1 d, (∀ k, (c k).totalDegree ≤ 1) ∧
      w = ∑ k, c k • v k := by
  classical
  obtain ⟨z,rfl⟩ := hw
  choose b hb using fun i => hs _ (z i).property
  refine ⟨fun j => ∑ i, MvPolynomial.X i * MvPolynomial.C (b i j),?_,?_⟩
  · intro k
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · change g (∑ i, y i * (z i).val) = _
    rw [map_sum]
    simp_rw [← he,hb,Finset.smul_sum,Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show MvPolynomial.C (b j i) = algebraMap ℚ (z1 d) (b j i) from rfl,
      algebraMap_smul]
end
section
variable {n : ℕ}
def z193 (v : Finset (z6 n)) (x : cbV v) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ i, k • x i ∈ Subring.closure (v : Set (z6 n))
def z191 (ρ : H →* z33 n) (v : Finset (z6 n)) (D : ℕ) : Prop :=
  ∀ (m k : ℕ) (E : Fin k → IntermediateField ℚ (AlgebraicClosure ℚ)),
    (∀ i, Module.Finite ℚ (E i)) →
    ∀ (χ : ∀ i, z2 m →* (E i)ˣ),
      (∀ i, ∃ j : E i →ₗ[ℚ] cbV v, Function.Injective j ∧ (∀ x, z193 v (j x)) ∧
        ∀ a, ∃ g : H, ∀ x l, ρ g (j x l) = j ((χ i a : E i) * x) l) →
      (∀ a, (∀ i, χ i a = 1) → a = 1) →
      m ≤ D * ∑ i, Module.finrank ℚ (E i)
end
def z358 (C p N : ℕ) := (C * (p+2)^p + 1) * N^p
def z278 (C p : ℕ) := C * (p+2)^p * (C * (p+2)^p + 1)^p
theorem z657 (C p N : ℕ) (hN : 0 < N) :
    let t := z358 C p N
    let L := (p+1)*t
    0 < L ∧ C * N^p * (1+L)^p < (t+1)^(p+1) ∧
      C * N^p * (1+(L-1))^p + 1 ≤ (z278 C p + 1) * N^(p+p*p) := by
  intro t L
  have ht : 0 < t := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hN)
  have hb : 1+L ≤ (p+2)*t := by
    calc
      _ ≤ t+L := Nat.add_le_add_right ht L
      _ = _ := by unfold L; ring
  have ha : C * N^p * (1+L)^p ≤ C * (p+2)^p * N^p * t^p := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb p)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  refine ⟨Nat.mul_pos (Nat.succ_pos _) ht,ha.trans_lt ?_,?_⟩
  · have hlt : C * (p+2)^p * N^p < t :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hN)
    rw [pow_succ']
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_lt hlt) (Nat.pow_pos ht)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
  · rw [add_mul,one_mul]
    refine Nat.add_le_add ?_ (Nat.pow_pos hN)
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.sub_le L 1) 1) p)).trans
    apply ha.trans
    unfold t z358 z278
    rw [pow_add, pow_mul, mul_pow]
    exact le_of_eq (by ring)
section
open Filter
variable {X V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup V] [Module ℚ V]
set_option maxHeartbeats 1300000 in
theorem z608 [Module.Finite ℚ X] (F G : X →ₗ[ℚ] V)
    (hi : Function.Injective F) :
    ∀ᶠ c : ℚ in cofinite, Function.Injective (F + c • G) := by
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective F
    (LinearMap.ker_eq_bot.mpr hi)
  let A := L.comp G
  have hfin : {x : ℚ | Module.End.HasEigenvalue A x}.Finite :=
    Module.End.finite_hasEigenvalue A
  have hav : ∀ᶠ c : ℚ in cofinite, ¬ Module.End.HasEigenvalue A (-c⁻¹) := by
    simp only [eventually_cofinite,not_not]
    exact hfin.preimage (show Set.InjOn (fun c : ℚ => -c⁻¹) _ from
      (neg_injective.comp inv_injective).injOn)
  filter_upwards [hav, (show ∀ᶠ c : ℚ in cofinite, c ≠ 0 by simp [eventually_cofinite])]
    with c hc hc0
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro x hx
  change x = 0
  by_contra hn
  apply hc
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨?_,hn⟩
  rw [Module.End.mem_eigenspace_iff]
  have he : F x + c • G x = 0 := hx
  have hu : L (F x) = x := congrArg (fun B : X →ₗ[ℚ] X => B x) hL
  have hm := congrArg L he
  rw [map_add,map_smul,hu,map_zero] at hm
  change L (G x) = _
  rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hm, inv_smul_smul₀ hc0]
set_option maxHeartbeats 1300000 in
theorem z718 (F G : X →ₗ[ℚ] V) [Module.Finite ℚ (LinearMap.range F)]
    (w : V) (hw : w ∉ LinearMap.range F)
    (hfin : ∀ c : ℚ, Module.Finite ℚ (LinearMap.range (F + c • G)))
    (hmax : ∀ c : ℚ, Module.finrank ℚ (LinearMap.range (F + c • G)) ≤
      Module.finrank ℚ (LinearMap.range F)) :
    ∀ᶠ c : ℚ in cofinite, w ∉ LinearMap.range (F + c • G) := by
  let P := Submodule.span ℚ ({w} : Set V)
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective F.rangeRestrict
    (by apply LinearMap.range_eq_top.mpr
        rintro ⟨x,z,rfl⟩
        exact ⟨z,rfl⟩)
  have hi : Function.Injective (P.mkQ.comp (F.comp s)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    change P.mkQ (F (s x)) = 0 at hx
    have he : F (s x) = x.val := congrArg
      (fun M : LinearMap.range F →ₗ[ℚ] LinearMap.range F => (M x).val) hs
    rw [he] at hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero P).mp hx)
    change x = 0
    by_cases h : a = 0
    · apply Subtype.ext
      rw [← ha,h,zero_smul]
      rfl
    apply False.elim
    apply hw
    have hm := (LinearMap.range F).smul_mem a⁻¹ x.property
    rwa [← ha,inv_smul_smul₀ h] at hm
  filter_upwards [z608 _ (P.mkQ.comp (G.comp s)) hi] with c hc
  let B := F + c • G
  let R := B.comp s
  have hqi : Function.Injective (P.mkQ.comp R) := by
    have e : P.mkQ.comp R = P.mkQ.comp (F.comp s) + c • P.mkQ.comp (G.comp s) := by
      ext x
      simp [R,B]
    rw [e]
    exact hc
  have hri : Function.Injective R := fun a b h => hqi (congrArg P.mkQ h)
  have : Module.Finite ℚ (LinearMap.range B) := hfin c
  have hr : LinearMap.range R = LinearMap.range B := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact ⟨s x,rfl⟩
    · rw [LinearMap.finrank_range_of_inj hri]
      exact hmax c
  intro h
  obtain ⟨x,hx⟩ := hr.symm.le h
  have hx0 : x = 0 := by
    apply hqi
    rw [LinearMap.comp_apply,hx,map_zero]
    exact (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span (Set.mem_singleton _))
  rw [hx0,map_zero] at hx
  exact hw (hx ▸ (LinearMap.range F).zero_mem)
end
section
open Filter
variable {A V : Type} [CommRing A] [Algebra ℚ A] [AddCommGroup V] [Module ℚ V]
  {d : ℕ}
set_option maxHeartbeats 1300000 in
theorem cbPure (U : Submodule ℚ A) (f : A →ₗ[ℚ] V)
    (t : ℕ) (hdt : 0 < d*t)
    (W : Submodule ℚ V) [Module.Finite ℚ W] (hW : ∀ x ∈ U ^ (d*t), f x ∈ W)
    (hdim : Module.finrank ℚ W < (t+1)^d) :
    ∃ y : Fin d → A, (∀ i, y i ∈ U) ∧
      ∀ w ∈ U, f (w ^ (d*t)) ∈ LinearMap.range (z71 U f y (d*t-1)) := by
  classical
  let B (y : Fin d → A) := z71 U f y (d*t-1)
  have hle (y : Fin d → A) (hy : ∀ i, y i ∈ U) : LinearMap.range (B y) ≤ W := by
    rintro _ ⟨z,rfl⟩
    apply hW
    change (∑ i, y i * (z i).val) ∈ U ^ (d*t)
    have hpow : U ^ (d*t) = U * U ^ (d*t-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdt]
    rw [hpow]
    exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (hy _) (z i).property
  let n (y : Fin d → A) := Module.finrank ℚ (LinearMap.range (B y))
  let P (k : ℕ) := ∃ y, (∀ i, y i ∈ U) ∧ n y = k
  have hex : ∃ k ≤ Module.finrank ℚ W, P k := by
    have h0 : ∀ i : Fin d, (0 : Fin d → A) i ∈ U := fun _ => U.zero_mem
    exact ⟨n 0,Submodule.finrank_mono (hle _ h0),0,h0,rfl⟩
  obtain ⟨k,hk,hpk⟩ := hex
  obtain ⟨y,hy,hny⟩ := Nat.findGreatest_spec hk hpk
  refine ⟨y,hy,?_⟩
  intro w hw
  by_contra hn
  have : Module.Finite ℚ (LinearMap.range (B y)) :=
    Submodule.finiteDimensional_of_le (hle _ hy)
  let z (α : Fin d → Fin (t+1)) (i : Fin d) := ((α i).val : ℚ) • w
  have hall (α : Fin d → Fin (t+1)) :
      ∀ᶠ c : ℚ in cofinite, f (w ^ (d*t)) ∉ LinearMap.range (B y + c • B (z α)) := by
    have hz (c : ℚ) : ∀ i, y i + c • z α i ∈ U :=
      fun i => U.add_mem (hy i) (U.smul_mem c (U.smul_mem _ hw))
    apply z718 (B y) (B (z α)) _ hn
    · intro c
      unfold B
      rw [← z220]
      exact Submodule.finiteDimensional_of_le (hle _ (hz c))
    · intro c
      change _ ≤ n y
      rw [hny]
      unfold B
      rw [← z220]
      apply le_of_not_gt
      intro hgt
      exact Nat.findGreatest_is_greatest hgt (Submodule.finrank_mono (hle _ (hz c)))
        (show P _ from ⟨_,hz c,rfl⟩)
  obtain ⟨c,hc,hallc⟩ := ((show ∀ᶠ c : ℚ in cofinite, c ≠ 0 by
    simp [eventually_cofinite]).and (eventually_all.mpr hall)).exists
  apply hdim.not_ge
  refine z475 U f t hy hw (fun j => c * (j.val : ℚ)) ?_ ?_ W hW
  · intro i j he
    apply Fin.ext
    exact_mod_cast (mul_left_cancel₀ hc he)
  · intro α
    have ha := hallc α
    unfold B at ha
    rw [← z220] at ha
    simpa only [z,mul_smul] using ha
end
section
variable {n r : ℕ}
def cbAct (ρ : H →* z33 n) (v : Finset (z6 n)) (ι : z2 r →* H) :
    z2 r →* Module.End ℚ (cbV v) where
  toFun a := {
    toFun x := fun l => ρ (ι a) (x l)
    map_add' := by intros; ext1; simp
    map_smul' := by
      intro c x
      funext l
      exact ((ρ (ι a)).toLinearEquiv.restrictScalars ℚ).map_smul c (x l) }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext l
    change ρ (ι 1) (x l) = x l
    rw [map_one,map_one]
    rfl
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro x
    funext l
    change ρ (ι (a*b)) (x l) = ρ (ι a) (ρ (ι b) (x l))
    rw [map_mul,map_mul]
    rfl
def cbF (ρ : H →* z33 n) (v : Finset (z6 n)) (ι : z2 r →* H) :
    z34 r →ₐ[ℚ] Module.End ℚ (cbV v) :=
  MonoidAlgebra.lift ℚ _ (z2 r) (cbAct ρ v ι)
theorem z370 (ρ : H →* z33 n) (v : Finset (z6 n)) (ι : z2 r →* H)
    (a : z2 r) (x : cbV v) (l : ↥v) :
    cbF ρ v ι (z63 r a) x l = ρ (ι a) (x l) := by
  have he : cbF ρ v ι (z63 r a) = cbAct ρ v ι a := by
    unfold cbF z63
    rw [MonoidAlgebra.lift_of]
  rw [he]
  rfl
def z92 (ρ : H →* z33 n) (v : Finset (z6 n)) (ι : z2 r →* H) :
    z34 r →ₗ[ℚ] cbV v where
  toFun a := cbF ρ v ι a (fun l => l.val)
  map_add' := by intros; rw [map_add]; rfl
  map_smul' := by intros; rw [map_smul]; rfl
theorem z189 (ρ : H →* z33 n) (v : Finset (z6 n)) (ι : z2 r →* H)
    (a : z2 r) : z92 ρ v ι (z63 r a) = fun l : ↥v => ρ (ι a) l.val :=
  funext (fun l => z370 ρ v ι a (fun j => j.val) l)
theorem z303 (ρ : H →* z33 n) (v : Finset (z6 n)) (ι : z2 r →* H)
    (a b : z34 r) :
    cbF ρ v ι a (z92 ρ v ι b) = z92 ρ v ι (a*b) := by
  change _ = cbF ρ v ι (a*b) (fun l => l.val)
  rw [map_mul]
  rfl
theorem cbAll (r : ℕ) (P : Submodule ℚ (z34 r))
    (h : ∀ a, z63 r a ∈ P) : ∀ z, z ∈ P := by
  intro z
  induction z using MonoidAlgebra.induction_on with
  | of a => exact h a
  | add x y hx hy => exact P.add_mem hx hy
  | smul c x hx => exact P.smul_mem _ hx
set_option maxHeartbeats 1300000 in
theorem cbSupp (ρ : H →* z33 n) (v : Finset (z6 n)) (hv : z93 ρ v)
    (ι : z2 r →* H) (x : LinearMap.range (z92 ρ v ι)) :
    z193 v x.val := by
  let S := Subring.closure (v : Set (z6 n))
  let P : Submodule ℚ (cbV v) := {
    carrier := {x | z193 v x}
    zero_mem' := ⟨1,by decide,fun _ => by simp⟩
    add_mem' := by
      rintro x y ⟨k,hk,hx⟩ ⟨m,hm,hy⟩
      refine ⟨m*k,Nat.mul_pos hm hk,fun i => ?_⟩
      change (m*k) • (x i + y i) ∈ S
      rw [smul_add,mul_smul,mul_comm m k,mul_smul]
      exact S.add_mem (S.nsmul_mem (hx i) m) (S.nsmul_mem (hy i) k)
    smul_mem' := by
      rintro c x ⟨k,hk,hx⟩
      refine ⟨c.den*k,Nat.mul_pos c.den_pos hk,fun i => ?_⟩
      change (c.den*k) • (c • x i) ∈ S
      rw [mul_smul,smul_comm k c,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,
        Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
      exact S.zsmul_mem (hx i) _ }
  obtain ⟨x,⟨z,rfl⟩⟩ := x
  refine cbAll r (P.comap (z92 ρ v ι)) ?_ z
  intro a
  rw [Submodule.mem_comap,z189]
  exact ⟨1,by decide,fun i => by simpa using hv (ι a) i.val i.property⟩
set_option maxHeartbeats 1300000 in
theorem cbDim (ρ : H →* z33 n) (v : Finset (z6 n)) (ι : z2 r →* H)
    (l m : ℕ) (h : Fits ρ v (ball ι l) m) :
    let W := (cbU r 1 ^ l : Submodule ℚ (z34 r)).map
      (z92 ρ v ι).rangeRestrict
    Module.Finite ℚ W ∧ Module.finrank ℚ W ≤ m := by
  intro W
  obtain ⟨B,hB,hd,hb⟩ := h
  let f := z92 ρ v ι
  have hle : cbU r l ≤ B.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change f (z63 r a) ∈ B
    unfold f
    rw [z189]
    exact hb _ ⟨a,ha,rfl⟩
  let g : W →ₗ[ℚ] B := ((LinearMap.range f).subtype.comp W.subtype).codRestrict B (by
    rintro ⟨x,z,hz,rfl⟩
    exact hle (z684 r l hz))
  have hi : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : B => t.val) h))
  exact ⟨Module.Finite.of_injective g hi,(LinearMap.finrank_le_finrank_of_injective hi).trans hd⟩
theorem cbStep (i : Fin r) (a : z2 r)
    (ha : a = z8 i ∨ a = (z8 i)⁻¹) :
    z63 r a ∈ cbU r 1 := by
  apply Submodule.subset_span
  refine ⟨a,?_,rfl⟩
  change cbLen a ≤ 1
  rcases ha with rfl | rfl <;> simp [cbLen,z8,apply_ite]
theorem z666 (a : z2 r) :
    ∏ i, z8 i ^ (a.toAdd i) = a := by
  apply Multiplicative.toAdd.injective
  funext j
  simp [z8,Finset.sum_apply]
end
section
variable {d n r : ℕ}
set_option maxHeartbeats 1300000 in
theorem cbSpan {M : Type} [AddCommGroup M] [Module ℚ M] [Module (z1 d) M]
    [IsScalarTower ℚ (z1 d) M]
    (g : z34 r →ₗ[ℚ] M) (hg : Function.Surjective g)
    (T : z2 r →* (M ≃ₗ[z1 d] M))
    (ht : ∀ a x, T a (g x) = g (z63 r a * x))
    (l : ℕ) {s : ℕ} (u : Fin s → M)
    (hs : ∀ x ∈ cbU r 1 ^ l, ∃ b : Fin s → ℚ, g x = ∑ j, b j • u j)
    (hl : ∀ (i : Fin r) (a : z2 r), a = z8 i ∨ a = (z8 i)⁻¹ →
      ∀ j : Fin s, ∃ c : Fin s → z1 d,
        (∀ k, (c k).totalDegree ≤ 1) ∧ T a (u j) = ∑ k, c k • u k) :
    Submodule.span (z1 d) (Set.range u) = ⊤ := by
  classical
  let P := Submodule.span (z1 d) (Set.range u)
  have hu (j : Fin s) : u j ∈ P := Submodule.subset_span (Set.mem_range_self j)
  have hact (i : Fin r) (a : z2 r) (ha : a = z8 i ∨ a = (z8 i)⁻¹) :
      ∀ x ∈ P, T a x ∈ P := by
    suffices h : P ≤ P.comap (T a).toLinearMap from fun _ hx => h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨c,_,hc⟩ := hl i a ha j
    change T a (u j) ∈ P
    rw [hc]
    exact Submodule.sum_mem _ fun k _ => P.smul_mem _ (hu k)
  have hp (i : Fin r) (z : ℤ) : ∀ x ∈ P, T (z8 i ^ z) x ∈ P := by
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [zpow_add,zpow_one,mul_comm,map_mul]
      exact hact i _ (Or.inl rfl) _ (ih x hx)
    | pred k ih =>
      intro x hx
      rw [sub_eq_add_neg,zpow_add,zpow_neg_one,mul_comm,map_mul]
      exact hact i _ (Or.inr rfl) _ (ih x hx)
  have hall (a : z2 r) : ∀ x ∈ P, T a x ∈ P := by
    rw [← z666 a]
    apply Finset.prod_induction (fun i => z8 i ^ (a.toAdd i)) (fun b => ∀ x ∈ P, T b x ∈ P)
    · intro b c hb hc x hx
      rw [map_mul]
      exact hb _ (hc _ hx)
    · simp
    · exact fun i _ => hp i _
  have h1 : g 1 ∈ P := by
    have hmem : (1 : z34 r) ∈ cbU r 1 ^ l := by
      simpa using (Submodule.pow_mem_pow _ (z499 r 1) l)
    obtain ⟨b,hb⟩ := hs _ hmem
    rw [hb]
    exact Submodule.sum_mem _ fun j _ => (P.restrictScalars ℚ).smul_mem _ (hu j)
  apply top_unique
  intro x _
  obtain ⟨z,rfl⟩ := hg x
  refine cbAll r ((P.restrictScalars ℚ).comap g) ?_ z
  intro a
  change g (z63 r a) ∈ P
  simpa only [ht,mul_one] using hall a _ h1
set_option maxHeartbeats 1300000 in
theorem z687 {M : Type} [AddCommGroup M] [Module ℚ M] [Module (z1 d) M]
    [IsScalarTower ℚ (z1 d) M]
    (g : z34 r →ₗ[ℚ] M) (hg : Function.Surjective g)
    (T : z2 r →* (M ≃ₗ[z1 d] M))
    (ht : ∀ a x, T a (g x) = g (z63 r a * x))
    (l : ℕ) (y : Fin d → z34 r)
    (he : ∀ i x, (MvPolynomial.X i : z1 d) • g x = g (y i * x))
    (h : ∀ x ∈ cbU r 1 ^ (l+1), g x ∈ LinearMap.range (z71 (cbU r 1) g y l))
    (m : ℕ) (hm : let W := (cbU r 1 ^ l : Submodule ℚ (z34 r)).map g
      Module.Finite ℚ W ∧ Module.finrank ℚ W ≤ m) :
    ∃ s ≤ m, ∃ u : Fin s → M, z259 T u := by
  let W := (cbU r 1 ^ l : Submodule ℚ (z34 r)).map g
  have : Module.Finite ℚ W := hm.1
  let s := Module.finrank ℚ W
  let b := Module.finBasis ℚ W
  let u (i : Fin s) : M := b i
  have hs (x) (hx : x ∈ cbU r 1 ^ l) : ∃ c : Fin s → ℚ, g x = ∑ j, c j • u j := by
    let z : W := ⟨g x, x,hx,rfl⟩
    refine ⟨b.repr z,?_⟩
    have e := congrArg W.subtype (b.sum_repr z)
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e.symm
  have hl (i : Fin r) (a : z2 r) (ha : a = z8 i ∨ a = (z8 i)⁻¹)
      (j : Fin s) : ∃ c : Fin s → z1 d,
        (∀ k, (c k).totalDegree ≤ 1) ∧ T a (u j) = ∑ k, c k • u k := by
    apply z743 g y (cbU r 1) l he u hs
    obtain ⟨z,hz,hj⟩ := (b j).property
    change g z = u j at hj
    rw [← hj,ht]
    apply h
    rw [pow_succ']
    exact Submodule.mul_mem_mul (cbStep i a ha) hz
  exact ⟨s,hm.2,u,cbSpan g hg T ht l u hs hl,hl⟩
set_option maxHeartbeats 1300000 in
theorem z624 (ρ : H →* z33 n) (v : Finset (z6 n)) (hv : z93 ρ v)
    (hs : z227 ρ v) (ι : z2 r →* H) (hi : Function.Injective ι)
    {D : ℕ} (ha : z191 ρ v D)
    [Module (z1 d) (LinearMap.range (z92 ρ v ι))]
    (T : z2 r →* (LinearMap.range (z92 ρ v ι) ≃ₗ[z1 d]
      LinearMap.range (z92 ρ v ι)))
    (ht : ∀ a x l, (T a x).val l = ρ (ι a) (x.val l))
    {b m : ℕ} (u : z2 m →* z2 r) (hu : Function.Injective u)
    (hr : r ≤ m + b) (hf : z232 T u b) :
    r ≤ (D+1) * b := by
  obtain ⟨k,E,hE,hd,χ,hj,hχ⟩ := hf
  have hm : m ≤ D * ∑ i, Module.finrank ℚ (E i) := by
    apply ha m k E hE χ
    · intro i
      obtain ⟨j,hji,hje⟩ := hj i
      refine ⟨(LinearMap.range (z92 ρ v ι)).subtype.comp j,
        Subtype.val_injective.comp hji,fun x => cbSupp ρ v hv ι (j x),?_⟩
      intro a
      refine ⟨ι (u a),?_⟩
      intro x l
      have e := ht (u a) (j x) l
      rw [hje] at e
      exact e.symm
    · intro a h
      have hT := hχ a h
      apply hu
      rw [map_one]
      apply hi
      rw [map_one]
      apply hs
      intro z hz
      let x := (z92 ρ v ι).rangeRestrict (z63 r 1)
      have hx : x.val ⟨z,hz⟩ = z := by
        change z92 ρ v ι (z63 r 1) _ = _
        rw [z189,map_one,map_one]
        rfl
      have e := ht (u a) x ⟨z,hz⟩
      rw [hT,hx] at e
      change x.val ⟨z,hz⟩ = ρ (ι (u a)) z at e
      rw [hx] at e
      rw [map_one,← e]
      rfl
  rw [Nat.succ_mul]
  exact hr.trans (Nat.add_le_add_right (hm.trans (Nat.mul_le_mul_left D hd)) b)
end
section
variable {n : ℕ}
def cbR (v : Finset (z6 n)) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ (↑(v.biUnion fun p => p.coeffs) : Set ℂ)
theorem z722 (v : Finset (z6 n)) (p : z6 n)
    (hp : p ∈ Subring.closure (v : Set (z6 n))) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff d p ∈ cbR v := by
  classical
  let S : Subring (z6 n) := {
    carrier := {p | ∀ i, MvPolynomial.coeff i p ∈ cbR v}
    zero_mem' := fun _ => by simp
    one_mem' := by
      intro i
      rw [MvPolynomial.coeff_one]
      split <;> simp
    add_mem' := by
      intro p q hp hq i
      rw [MvPolynomial.coeff_add]
      exact (cbR v).add_mem (hp i) (hq i)
    neg_mem' := by
      intro p hp i
      rw [MvPolynomial.coeff_neg]
      exact (cbR v).neg_mem (hp i)
    mul_mem' := by
      intro p q hp hq i
      rw [MvPolynomial.coeff_mul]
      exact Subalgebra.sum_mem _ fun _ _ => (cbR v).mul_mem (hp _) (hq _) }
  have h : Subring.closure (v : Set (z6 n)) ≤ S := by
    apply Subring.closure_le.mpr
    intro q hq i
    by_cases hz : MvPolynomial.coeff i q = 0
    · rw [hz]; exact (cbR v).zero_mem
    apply Algebra.subset_adjoin
    apply Finset.mem_biUnion.mpr
    exact ⟨q,hq,Finset.mem_image.mpr ⟨i,MvPolynomial.mem_support_iff.mpr hz,rfl⟩⟩
  exact h hp d
variable {E : Type} [Field E] [NumberField E]
set_option maxHeartbeats 800000 in
theorem z753 [Fintype (E →ₐ[ℚ] ℂ)]
    (s : Finset (E →ₐ[ℚ] ℂ)) (σ : E →ₐ[ℚ] ℂ)
    (hs : σ ∉ s) (a : (E →ₐ[ℚ] ℂ) → ℂ)
    (h : ∀ x : E, a σ * σ x + ∑ τ ∈ s, a τ * τ x = 0) : a σ = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using h 1
  | @insert τ s ht ih =>
    have hne : σ ≠ τ := fun he => hs (Finset.mem_insert.mpr (Or.inl he))
    have hns : σ ∉ s := fun h0 => hs (Finset.mem_insert_of_mem h0)
    obtain ⟨z,hz⟩ : ∃ z : E, σ z ≠ τ z := by
      by_contra! he
      exact hne (AlgHom.ext he)
    let b (u : E →ₐ[ℚ] ℂ) := a u * (u z - τ z)
    have hb : b σ = 0 := by
      apply ih hns b
      intro x
      have h1 := h (z*x)
      have h2 := h x
      rw [Finset.sum_insert ht] at h1 h2
      have he (u : E →ₐ[ℚ] ℂ) : b u * u x =
          a u * u (z*x) - τ z * (a u * u x) := by
        unfold b
        rw [map_mul]
        ring
      simp_rw [he]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      rw [map_mul τ] at h1
      linear_combination h1 - τ z * h2
    exact (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hz)
end
section
variable {n m : ℕ} {E : Type} [Field E] [NumberField E]
set_option maxHeartbeats 1000000 in
theorem z555 (S : Subalgebra ℤ ℂ) [IsNoetherianRing S] (w z : ℂ)
    (hz : z ≠ 0) (k : ℕ) (c : Fin k → ℂ)
    (hw : ∀ i : ℕ, w ^ i * z ∈ Submodule.span S (Set.range c)) :
    IsIntegral S w := by
  classical
  let P := Submodule.span S (Set.range fun i : ℕ => w ^ i * z)
  let Q := Submodule.span S (Set.range c)
  have hf : Q.FG := Submodule.fg_span (Set.finite_range _)
  have hle : P ≤ Q := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hw i)
  have : IsNoetherian S Q := isNoetherian_of_fg_of_noetherian Q hf
  have hfg : P.FG := by
    have hf' := (IsNoetherian.noetherian (P.comap Q.subtype)).map Q.subtype
    have he : (P.comap Q.subtype).map Q.subtype = P := by
      apply le_antisymm
      · rintro _ ⟨x,hx,rfl⟩
        exact hx
      · intro x hx
        exact ⟨⟨x,hle hx⟩,hx,rfl⟩
    rwa [he] at hf'
  have hne : P ≠ ⊥ := by
    intro he
    have hm : w ^ 0 * z ∈ P := Submodule.subset_span (Set.mem_range_self 0)
    simp [he,hz] at hm
  have hmul : ∀ x ∈ P, w * x ∈ P := by
    suffices P ≤ P.comap (LinearMap.mul S ℂ w) from fun _ hx => this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change w * (w ^ i * z) ∈ P
    rw [← mul_assoc,← pow_succ']
    exact Submodule.subset_span (Set.mem_range_self (i+1))
  exact isIntegral_of_smul_mem_submodule P hne hfg w hmul
set_option maxHeartbeats 1300000 in
theorem z565 (ρ : H →* z33 n) (v : Finset (z6 n))
    (hv : z93 ρ v)
    (coord : ∀ h : E →ₗ[ℚ] ℂ, h 1 ≠ 0 →
      ∃ (σ : E →ₐ[ℚ] ℂ) (k : ℕ) (b : Fin k → E) (c : Fin k → ℂ)
        (z : ℂ), z ≠ 0 ∧ ∀ x, σ x * z = ∑ i, c i * h (x * b i))
    (χ : z2 m →* Eˣ)
    (j : E →ₗ[ℚ] cbV v) (hi : Function.Injective j)
    (hs : ∀ x, z193 v (j x))
    (ha : ∀ a, ∃ g : H, ∀ x l, ρ g (j x l) = j ((χ a : E) * x) l) :
    ∃ σ : E →ₐ[ℚ] ℂ, ∀ a, IsIntegral (cbR v) (σ (χ a)) := by
  classical
  have hne : j 1 ≠ 0 := (map_ne_zero_iff j hi).mpr one_ne_zero
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
  obtain ⟨d,hd⟩ : ∃ d, MvPolynomial.coeff d (j 1 l) ≠ 0 := by
    by_contra! hh
    apply hl
    apply MvPolynomial.ext
    intro d
    simp [hh d]
  let h : E →ₗ[ℚ] ℂ :=
    ((MvPolynomial.lcoeff ℂ d).restrictScalars ℚ).comp
      ((LinearMap.proj l).comp j)
  obtain ⟨σ,k,b,c,z,hz,he⟩ := coord h hd
  let S := cbR v
  have : Algebra.FiniteType ℤ S :=
    Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet _)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  have hstable (g : H) (p : z6 n)
      (hp : p ∈ Subring.closure (v : Set (z6 n))) :
      ρ g p ∈ Subring.closure (v : Set (z6 n)) := by
    let R := Subring.closure (v : Set (z6 n))
    have hle : R ≤ R.comap (ρ g).toAlgHom.toRingHom :=
      Subring.closure_le.mpr (fun x hx => hv g x hx)
    exact hle hp
  choose t ht hmem using fun i => hs (b i)
  have hco (a : z2 m) (i : Fin k) : (t i : ℂ) * h ((χ a : E) * b i) ∈ S := by
    obtain ⟨g,hg⟩ := ha a
    have h1 := z722 v _ (hstable g _ (hmem i l)) d
    rw [map_nsmul,hg,MvPolynomial.coeff_smul,nsmul_eq_mul] at h1
    exact h1
  refine ⟨σ,fun a => ?_⟩
  let u (i : Fin k) := c i / (t i : ℂ)
  apply z555 S _ z hz k u
  intro e
  rw [← map_pow,← Units.val_pow_eq_pow_val, ← map_pow, he]
  apply Submodule.sum_mem
  intro i _
  have ht0 : (t i : ℂ) ≠ 0 := by exact_mod_cast (ht i).ne'
  let s : S := ⟨_, hco (a^e) i⟩
  have heq : c i * h ((χ (a ^ e) : E) * b i) = s • u i := by
    change _ = (t i * h ((χ (a ^ e) : E) * b i)) * (c i / (t i : ℂ))
    field_simp
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
end
section
def z108 (Z : ℕ) (x : ℂ) : Prop :=
  ∃ k : ℕ, IsIntegral ℤ ((Z : ℂ)^k * x)
theorem z108.mono {Z : ℕ} {x : ℂ} {k l : ℕ} (h : IsIntegral ℤ ((Z : ℂ)^k*x))
    (hle : k ≤ l) : IsIntegral ℤ ((Z : ℂ)^l * x) := by
  rw [← Nat.sub_add_cancel hle,pow_add,mul_assoc]
  exact ((isIntegral_natCast (R := ℤ) (B := ℂ) Z).pow _).mul h
def z479 (Z : ℕ) : Subring ℂ where
  carrier := {x | z108 Z x}
  one_mem' := ⟨0,by simp [isIntegral_one]⟩
  zero_mem' := ⟨0,by simp [isIntegral_zero]⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨max k l,?_⟩
    rw [mul_add]
    exact (z108.mono hk (le_max_left _ _)).add (z108.mono hl (le_max_right _ _))
  neg_mem' := by
    rintro x ⟨k,hk⟩
    exact ⟨k,by rw [mul_neg]; exact hk.neg⟩
  mul_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact hk.mul hl
open Polynomial in
theorem z350 (Z : ℕ) (p : Polynomial ℂ) (hp : p.Monic)
    (h : ∀ i, z108 Z (p.coeff i)) :
    ∃ l : ℕ, ∀ i, IsIntegral ℤ ((p.scaleRoots ((Z : ℂ)^l)).coeff i) := by
  classical
  unfold z108 at h
  choose k hk using h
  let l := ∑ i ∈ Finset.range p.natDegree, k i
  let q := p.scaleRoots ((Z : ℂ)^l)
  have hq (i : ℕ) : IsIntegral ℤ (q.coeff i) := by
    unfold q
    rw [coeff_scaleRoots,mul_comm]
    rcases lt_trichotomy i p.natDegree with ht|ht|ht
    · rw [← pow_mul]
      apply z108.mono (hk i)
      exact (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    · simp [ht,hp.coeff_natDegree,isIntegral_one]
    · simp [coeff_eq_zero_of_natDegree_lt ht,isIntegral_zero]
  exact ⟨l,hq⟩
end
section
variable {E : Type} [Field E] [NumberField E]
set_option maxHeartbeats 1300000 in
theorem z386 (h : E →ₗ[ℚ] ℂ) (hh : h 1 ≠ 0) :
    ∃ (σ : E →ₐ[ℚ] ℂ) (k : ℕ) (b : Fin k → E) (c : Fin k → ℂ)
      (z : ℂ), z ≠ 0 ∧ ∀ x, σ x * z = ∑ i, c i * h (x * b i) := by
  classical
  let d := Module.finrank ℚ E
  let b := Module.finBasis ℚ E
  let U := (E →ₐ[ℚ] ℂ) → ℂ
  let V := Fin d → ℂ
  let F (a : U) : E →ₗ[ℚ] ℂ := ∑ τ : E →ₐ[ℚ] ℂ, a τ • τ.toLinearMap
  have hF (a : U) (x : E) : F a x = ∑ τ : E →ₐ[ℚ] ℂ, a τ * τ x := by
    unfold F
    rw [LinearMap.sum_apply]
    rfl
  let T : U →ₗ[ℂ] V := {
    toFun a i := F a (b i)
    map_add' := by
      intro x y
      funext i
      change F (x+y) (b i) = F x (b i) + F y (b i)
      rw [hF,hF,hF,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro τ _
      exact add_mul (x τ) (y τ) (τ (b i))
    map_smul' := by
      intro c x
      funext i
      change F (c • x) (b i) = c * F x (b i)
      rw [hF,hF,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      exact mul_assoc c (x τ) (τ (b i)) }
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro a ha
    have he : F a = 0 := by
      apply b.ext
      intro i
      exact congrFun (show T a = 0 from ha) i
    change a = 0
    funext σ
    apply z753 (Finset.univ.erase σ) σ (Finset.notMem_erase _ _) a
    intro x
    rw [Finset.add_sum_erase _ (fun τ : E →ₐ[ℚ] ℂ => a τ * τ x) (Finset.mem_univ σ)]
    rw [← hF,he]
    rfl
  have ht : LinearMap.range T = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [LinearMap.finrank_range_of_inj hi,finrank_top]
    simp only [U,V,Module.finrank_pi,Fintype.card_fin,AlgHom.card ℚ E ℂ,d,le_refl]
  obtain ⟨a,ha⟩ := LinearMap.range_eq_top.mp ht (fun i => h (b i))
  have eh : F a = h := b.ext (fun i => congrFun ha i)
  obtain ⟨σ,hσ⟩ : ∃ σ, a σ ≠ 0 := by
    by_contra! he
    apply hh
    rw [← eh,hF]
    simp [he]
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.mpr hi)
  let f : V →ₗ[ℂ] ℂ := (LinearMap.proj σ).comp L
  let e (i : Fin d) : V := fun j => if j = i then 1 else 0
  have he (y : V) : f y = ∑ i, f (e i) * y i := by
    have hy : ∑ i, y i • e i = y := by
      have he' (i : Fin d) : y i • e i = Pi.single i (y i) := by
        funext j
        change y i * (if j = i then 1 else 0) = _
        by_cases h : j = i
        · simp [h]
        · rw [Pi.single_eq_of_ne h,if_neg h,mul_zero]
      rw [Finset.sum_congr rfl (fun i _ => he' i)]
      exact Finset.univ_sum_single y
    conv => lhs; rw [← hy,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨σ,d,b,fun i => f (e i),a σ,hσ,?_⟩
  intro x
  let u : U := fun τ => τ x * a τ
  have hu : L (T u) = u := congrArg (fun q : U →ₗ[ℂ] U => q u) hL
  have hx (i : Fin d) : T u i = h (x * b i) := by
    change F u (b i) = _
    rw [← eh,hF,hF]
    apply Finset.sum_congr rfl
    intro τ _
    rw [map_mul]
    unfold u
    ring
  calc
    σ x * a σ = f (T u) := (congrFun hu σ).symm
    _ = _ := by rw [he]; simp only [hx]
end
section
open Polynomial
theorem z660 (s : Finset ℂ) (hs : ∀ x ∈ s, IsAlgebraic ℚ x) :
    ∃ Z : ℕ, 0 < Z ∧ ∀ x ∈ s, z108 Z x := by
  classical
  have h (x : ↥s) : ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : ℂ) * x.val) := by
    have hx : IsAlgebraic ℤ (x.val : ℂ) := by
      exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (hs _ x.property)
    obtain ⟨z,hz,ht⟩ := hx.exists_integral_multiple
    refine ⟨z.natAbs,Int.natAbs_pos.mpr hz,?_⟩
    rw [← Int.cast_natCast,Int.natCast_natAbs]
    by_cases h0 : 0 ≤ z
    · rw [abs_of_nonneg h0]
      simpa only [zsmul_eq_mul] using ht
    · rw [abs_of_neg (lt_of_not_ge h0),Int.cast_neg,neg_mul]
      exact IsIntegral.neg (by simpa only [zsmul_eq_mul] using ht)
  choose n hn hi using h
  let Z := ∏ x, n x
  refine ⟨Z,Finset.prod_pos (fun x _ => hn x),?_⟩
  intro x hx
  let y : ↥s := ⟨x,hx⟩
  obtain ⟨b,hb⟩ := (Finset.dvd_prod_of_mem n (Finset.mem_univ y) : n y ∣ Z)
  refine ⟨1,?_⟩
  rw [pow_one,show Z = n y * b from hb,Nat.cast_mul,mul_comm (n y : ℂ),mul_assoc]
  exact (isIntegral_natCast (R := ℤ) (B := ℂ) b).mul (hi y)
set_option maxHeartbeats 1700000 in
theorem z477 (Z : ℕ) (p : Polynomial ℂ) (hp : p.Monic)
    (h : ∀ i, z108 Z (p.coeff i)) (x : ℂ) (hx : p.eval x = 0) : z108 Z x := by
  obtain ⟨l,hl⟩ := z350 Z p hp h
  let u := (Z : ℂ)^l
  let q := p.scaleRoots u
  have hq : q.Monic := (monic_scaleRoots_iff u).mpr hp
  have he : q.eval (u*x) = 0 := by
    unfold q
    rw [scaleRoots_eval_mul,hx,mul_zero]
  have hd : q.natDegree ≠ 0 := by
    intro h0
    have h1 : q = 1 := by
      ext i
      cases i with
      | zero =>
        have hq' := hq.coeff_natDegree
        rw [h0] at hq'
        simpa using hq'
      | succ i =>
        rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i+1 by omega)]
        exact (coeff_eq_zero_of_natDegree_lt (show (1 : ℂ[X]).natDegree < i.succ by simp)).symm
    simp [h1] at he
  refine ⟨l,IsIntegral.of_aeval_monic_of_isIntegral_coeff hq hd ?_ hl⟩
  rw [show eval ((Z : ℂ)^l * x) q = 0 from he]
  exact isIntegral_zero
end
section
open Polynomial
theorem z755 (K R : Type) [Field K] [IsAlgClosed K] [CommRing R]
    [Nontrivial R] [Algebra K R] [Algebra.FiniteType K R] :
    Nonempty (R →ₐ[K] K) := by
  classical
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let φ : (R ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ K m)⟩
set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 2400000 in
theorem z411 (s : Finset ℂ) :
    ∃ Z : ℕ, 0 < Z ∧ ∀ x : ℂ, IsAlgebraic ℚ x →
      IsIntegral (Algebra.adjoin ℤ (s : Set ℂ)) x → z108 Z x := by
  classical
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  let A := Algebra.adjoin ℤ (s : Set ℂ)
  let S := Algebra.adjoin K (s : Set ℂ)
  have : Algebra.FiniteType K S := Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet _)
  obtain ⟨π⟩ := z755 K S
  let F : S →+* ℂ := (algebraMap K ℂ).comp π.toRingHom
  have hAS : A.toSubring ≤ S.toSubring := by
    change Algebra.adjoin ℤ (s : Set ℂ) ≤ S.restrictScalars ℤ
    exact Algebra.adjoin_le fun y h => Algebra.subset_adjoin h
  let ι : A →+* S := Subring.inclusion hAS
  let f : A →+* ℂ := F.comp ι
  let a (i : ↥s) : A := ⟨_,Algebra.subset_adjoin i.property⟩
  let t := Finset.univ.image (fun i => f (a i))
  have ht : ∀ y ∈ t, IsAlgebraic ℚ y := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact mem_algebraicClosure_iff.mp (π (ι (a i))).property
  obtain ⟨Z,hZ,h⟩ := z660 t ht
  have hden (y : A) : z108 Z (f y) := by
    suffices hle : A.toSubring ≤ ((z479 Z).comap F).map S.val.toRingHom by
      obtain ⟨z,hz,he⟩ := hle y.property
      have hy : z = ι y := Subtype.ext he
      rw [hy] at hz
      exact hz
    unfold A
    rw [Algebra.adjoin_int]
    apply Subring.closure_le.mpr
    intro z hz
    let i : ↥s := ⟨z,hz⟩
    exact ⟨ι (a i),h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩
  refine ⟨Z,hZ,?_⟩
  intro x hx hx'
  let y : K := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  let z : S := algebraMap K S y
  have hz : F z = x := by
    change algebraMap K ℂ (π (algebraMap K S y)) = x
    rw [π.commutes]
    rfl
  obtain ⟨p,hp,he⟩ := hx'
  have hzero : p.eval₂ ι z = 0 := by
    have hi : Function.Injective S.val.toRingHom := Subtype.val_injective
    apply hi
    rw [map_zero,hom_eval₂]
    exact he
  apply z477 Z (p.map f) (hp.map f) (fun i => by rw [coeff_map]; exact hden _) x
  rw [← hz,eval_map]
  have e := congrArg F hzero
  rw [map_zero,hom_eval₂] at e
  exact e
end
section
def z265 (E : Type) [Field E] [NumberField E] (Z : ℕ) : Prop :=
  ∃ (s : ℕ) (_ : s ≤ Z * Module.finrank ℚ E)
    (ord : Eˣ →* Multiplicative (Fin s → ℤ)),
      ∀ x : Eˣ, (∃ k : ℕ, IsIntegral ℤ ((Z : E)^k * x.val)) →
        (∃ k : ℕ, IsIntegral ℤ ((Z : E)^k * (x⁻¹ : Eˣ).val)) →
        ord x = 1 → IsIntegral ℤ x.val ∧ IsIntegral ℤ (x⁻¹ : Eˣ).val
open scoped NumberField
end
section
open scoped NumberField
open IsDedekindDomain
variable (E : Type) [Field E] [NumberField E]
set_option maxHeartbeats 1800000 in
theorem z656 (Z : ℕ)
    (S : Finset (Ideal (𝓞 E))) (hS : S.card ≤ Z * Module.finrank ℚ E)
    (hv : ∀ v : HeightOneSpectrum (𝓞 E), (Z : 𝓞 E) ∈ v.asIdeal → v.asIdeal ∈ S) :
    z265 E Z := by
  classical
  let e := S.equivFin
  let P (i : Fin S.card) (v : HeightOneSpectrum (𝓞 E)) :=
    v.asIdeal = (e.symm i).val
  let V (i : Fin S.card) (x : Eˣ) : WithZero (Multiplicative ℤ) :=
    if h : ∃ v, P i v then (Classical.choose h).valuation E x.val else 1
  have hne (v : HeightOneSpectrum (𝓞 E)) (x : Eˣ) : v.valuation E x.val ≠ 0 := by
    intro he
    have h := congrArg (v.valuation E) x.val_inv
    rw [map_mul,he,zero_mul,map_one] at h
    exact zero_ne_one h
  let ord : Eˣ →* Multiplicative (Fin S.card → ℤ) := {
    toFun x := Multiplicative.ofAdd (fun i => (V i x).log)
    map_one' := by
      apply Multiplicative.toAdd.injective
      funext i
      change (V i 1).log = 0
      unfold V
      split <;> simp
    map_mul' := by
      intro x y
      apply Multiplicative.toAdd.injective
      funext i
      change (V i (x*y)).log = (V i x).log + (V i y).log
      unfold V
      split
      · rw [Units.val_mul,map_mul,WithZero.log_mul (hne _ _) (hne _ _)]
      · simp }
  have aux (x : Eˣ) (hx : ∃ k : ℕ, IsIntegral ℤ ((Z : E)^k * x.val))
      (ho : ord x = 1) : IsIntegral ℤ x.val := by
    suffices h : x.val ∈ (algebraMap (𝓞 E) E).range by
      obtain ⟨a,ha⟩ := h
      rw [← ha]
      exact NumberField.RingOfIntegers.isIntegral_coe a
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    by_cases h : (Z : 𝓞 E) ∈ v.asIdeal
    · let i := e ⟨v.asIdeal,hv v h⟩
      have hp : ∃ w, P i w := ⟨v,by simp [P,i]⟩
      have hw : Classical.choose hp = v := by
        apply HeightOneSpectrum.ext
        have ha := Classical.choose_spec hp
        simpa [P,i] using ha
      have he : (V i x).log = 0 := congrArg
        (fun a : Multiplicative (Fin S.card → ℤ) => a.toAdd i) ho
      unfold V at he
      rw [dif_pos hp,hw] at he
      have hf := WithZero.exp_log (hne v x)
      rw [he] at hf
      apply le_of_eq
      exact hf.symm
    · have hz : v.valuation E (Z : E) = 1 := by
        simpa using (v.valuation_eq_one_iff_notMem (K := E)).mpr h
      obtain ⟨k,hk⟩ := hx
      let r : 𝓞 E := ⟨_,hk⟩
      have hm : v.valuation E ((Z : E)^k*x.val) ≤ 1 := v.valuation_le_one r
      rwa [map_mul,map_pow,hz,one_pow,one_mul] at hm
  refine ⟨S.card,hS,ord,?_⟩
  intro x hx hx' ho
  exact ⟨aux x hx ho,aux x⁻¹ hx' (by rw [map_inv,ho,inv_one])⟩
set_option maxHeartbeats 800000 in
theorem z748 :
    Module.finrank ℤ (Additive (𝓞 E)ˣ) ≤ Module.finrank ℚ E := by
  rw [NumberField.Units.finrank_eq,NumberField.Units.rank.eq_1,← AlgHom.card ℚ E ℂ]
  apply (Nat.sub_le _ _).trans
  exact Fintype.card_le_of_surjective
    (fun σ : E →ₐ[ℚ] ℂ => NumberField.InfinitePlace.mk σ.toRingHom)
    (by
      rintro ⟨v,σ,rfl⟩
      exact ⟨σ.toRatAlgHom,rfl⟩)
end
section
open scoped NumberField
open IsDedekindDomain
theorem z430 {R : Type} [CommRing R] (P : Ideal R) [hp : P.IsPrime]
    (Z : ℕ) (hZ : 0 < Z) (h : (Z : R) ∈ P) :
    ∃ p : ℕ, p.Prime ∧ p ≤ Z ∧ (p : R) ∈ P := by
  induction Z using Nat.strong_induction_on with
  | h Z ih =>
    by_cases hz : Z = 1
    · subst Z
      rw [Nat.cast_one] at h
      exact (hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)).elim
    obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd hz
    have hle := Nat.le_of_dvd hZ hd
    obtain ⟨b,hb⟩ := hd
    rw [hb,Nat.cast_mul] at h
    rcases hp.mem_or_mem h with h1|h2
    · exact ⟨p,hp',hle,h1⟩
    have hb0 : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hZ : 0 < p * b)
    have hlt : b < Z := by
      rw [hb]
      simpa using Nat.mul_lt_mul_of_pos_right hp'.one_lt hb0
    obtain ⟨q,hq,hle',hmem⟩ := ih b hlt hb0 h2
    exact ⟨q,hq,hle'.trans hlt.le,hmem⟩
variable (E : Type) [Field E] [NumberField E]
set_option maxHeartbeats 1600000 in
theorem z465 (Z : ℕ) (hZ : 0 < Z) : z265 E Z := by
  classical
  let s := (Finset.Icc 1 Z).filter Nat.Prime
  let P (i : ↥s) : Ideal ℤ := Ideal.span {(i.val : ℤ)}
  have hp (i : ↥s) : (P i).IsPrime := by
    have hi := (Finset.mem_filter.mp i.property).2
    have he : Prime (i.val : ℤ) := by
      simpa only [Int.prime_iff_natAbs_prime,Int.natAbs_natCast] using hi
    exact (Ideal.span_singleton_prime he.ne_zero).mpr he
  have hn (i : ↥s) : P i ≠ ⊥ := by
    have hi := (Finset.mem_filter.mp i.property).2
    exact mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hi.ne_zero)
  let S (i : ↥s) : Finset (Ideal (𝓞 E)) := IsDedekindDomain.primesOverFinset (P i) (𝓞 E)
  have hcard (i : ↥s) : (S i).card ≤ Module.finrank ℚ E := by
    have : (P i).IsMaximal := Ring.DimensionLEOne.maximalOfPrime (hn i) (hp i)
    exact Ideal.card_primesOverFinset_le_finrank (𝓞 E) ℚ E (hn i)
  apply z656 E Z (Finset.univ.biUnion S)
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i : ↥s, Module.finrank ℚ E := Finset.sum_le_sum fun i _ => hcard i
      _ = s.card * Module.finrank ℚ E := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by
        have hh : s.card ≤ (Finset.Icc 1 Z).card := Finset.card_filter_le _ _
        simpa using hh)
  intro v hv
  obtain ⟨p,hp',hle,hmem⟩ := z430 _ Z hZ hv
  let i : ↥s := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.pos,hle⟩,hp'⟩⟩
  have hsub : P i ≤ Ideal.under ℤ v.asIdeal := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change algebraMap ℤ (𝓞 E) (p : ℤ) ∈ v.asIdeal
    simpa using hmem
  have hm : (P i).IsMaximal := Ring.DimensionLEOne.maximalOfPrime (hn i) (hp i)
  have hl : v.asIdeal.LiesOver (P i) := ⟨hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hsub⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  exact (IsDedekindDomain.mem_primesOverFinset_iff (hn i) (𝓞 E)).mpr ⟨inferInstance,hl⟩
end
section
set_option maxHeartbeats 1000000 in
theorem z462 {I : Type} (A : I → Type) [∀ i, AddCommGroup (A i)]
    [∀ i, Module.Finite ℤ (A i)] (s : Finset I)
    {M : Type} [AddCommGroup M] [Module.Finite ℤ M]
    (g : ∀ i, M →ₗ[ℤ] A i)
    (h : ∀ x, (∀ i ∈ s, g i x = 0) → x = 0) :
    Module.finrank ℤ M ≤ ∑ i ∈ s, Module.finrank ℤ (A i) := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    let f : M →ₗ[ℤ] (Fin 0 → ℤ) := 0
    have hi : Function.Injective f := by
      intro x y _
      rw [h x (by simp), h y (by simp)]
    simpa only [Module.finrank_pi,Fintype.card_fin,Finset.sum_empty] using
      LinearMap.finrank_le_finrank_of_injective hi
  | @insert i s his ih =>
    let f := g i
    have hk : Module.finrank ℤ (LinearMap.ker f) ≤ ∑ j ∈ s, Module.finrank ℤ (A j) := by
      apply ih (fun j => (g j).comp (LinearMap.ker f).subtype)
      intro x hx
      apply Subtype.ext
      apply h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact x.property
      · exact hx j hj
    have hr : Module.finrank ℤ (LinearMap.range f) ≤ Module.finrank ℤ (A i) :=
      LinearMap.finrank_le_finrank_of_injective (LinearMap.range f).subtype_injective
    have he := (LinearMap.ker f).finrank_quotient_add_finrank
    rw [f.quotKerEquivRange.finrank_eq] at he
    rw [Finset.sum_insert his]
    exact he.symm.le.trans (Nat.add_le_add hr hk)
open scoped NumberField
theorem z536 {M E : Type} [AddCommGroup M]
    [Field E] [NumberField E]
    (χ : Multiplicative M →* Eˣ)
    (h : ∀ a, IsIntegral ℤ (χ a).val ∧ IsIntegral ℤ ((χ a)⁻¹ : Eˣ).val) :
    ∃ g : M →ₗ[ℤ] Additive (𝓞 E)ˣ, ∀ x, g x = 0 → χ (Multiplicative.ofAdd x) = 1 := by
  let u (a : Multiplicative M) : (𝓞 E)ˣ := {
    val := ⟨_,(h a).1⟩
    inv := ⟨_,(h a).2⟩
    val_inv := Subtype.ext (χ a).val_inv
    inv_val := Subtype.ext (χ a).inv_val }
  let f : M →+ Additive (𝓞 E)ˣ := {
    toFun x := Additive.ofMul (u (Multiplicative.ofAdd x))
    map_zero' := by
      change Additive.ofMul (u 1) = Additive.ofMul 1
      apply congrArg Additive.ofMul
      apply Units.ext
      apply Subtype.ext
      change (χ 1).val = 1
      rw [map_one]
      rfl
    map_add' := by
      intro x y
      apply congrArg Additive.ofMul
      apply Units.ext
      apply Subtype.ext
      change (χ (Multiplicative.ofAdd x * Multiplicative.ofAdd y)).val =
        (χ (Multiplicative.ofAdd x)).val * (χ (Multiplicative.ofAdd y)).val
      rw [map_mul,Units.val_mul] }
  refine ⟨f.toIntLinearMap,?_⟩
  intro x hx
  have he : u (Multiplicative.ofAdd x) = 1 := Additive.ofMul.injective hx
  apply Units.ext
  exact congrArg (fun a : (𝓞 E)ˣ => (a.val : E)) he
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
theorem z746 {m k Z : ℕ} (E : Fin k → Type) [∀ i, Field (E i)]
    [∀ i, NumberField (E i)]
    (χ : ∀ i, z2 m →* (E i)ˣ)
    (hp : ∀ i, z265 (E i) Z)
    (hd : ∀ i a, ∃ l : ℕ, IsIntegral ℤ ((Z : E i)^l * (χ i a).val))
    (hi : ∀ a, (∀ i, χ i a = 1) → a = 1) :
    m ≤ (Z+1) * ∑ i, Module.finrank ℚ (E i) := by
  classical
  unfold z265 at hp
  choose s hs ord ho using hp
  let I := Σ i, Fin (s i)
  let f₀ : (Fin m → ℤ) →+ (I → ℤ) := {
    toFun x j := (ord j.1 (χ j.1 (Multiplicative.ofAdd x))).toAdd j.2
    map_zero' := by
      funext j
      change (ord j.1 (χ j.1 1)).toAdd j.2 = 0
      rw [map_one,map_one]; rfl
    map_add' := by
      intro x y
      funext j
      change (ord j.1 (χ j.1 (Multiplicative.ofAdd x * Multiplicative.ofAdd y))).toAdd j.2 =
        (ord j.1 (χ j.1 (Multiplicative.ofAdd x))).toAdd j.2 +
        (ord j.1 (χ j.1 (Multiplicative.ofAdd y))).toAdd j.2
      rw [map_mul,map_mul]; rfl }
  let f := f₀.toIntLinearMap
  let M := LinearMap.ker f
  let ψ (i : Fin k) : Multiplicative ↥M →* (E i)ˣ := {
    toFun x := χ i (Multiplicative.ofAdd x.toAdd.val)
    map_one' := map_one (χ i)
    map_mul' x y := map_mul (χ i) _ _ }
  have hu (i) (x : Multiplicative ↥M) :
      IsIntegral ℤ (ψ i x).val ∧ IsIntegral ℤ ((ψ i x)⁻¹ : (E i)ˣ).val := by
    apply ho i (ψ i x) (hd i _)
    · rw [← map_inv]
      exact hd i (Multiplicative.ofAdd x.toAdd.val)⁻¹
    · apply Multiplicative.toAdd.injective
      funext j
      exact congrFun (show f x.toAdd.val = 0 from x.toAdd.property) ⟨i,j⟩
  choose g hg using fun i => z536 (ψ i) (hu i)
  have hk : Module.finrank ℤ ↥M ≤ ∑ i, Module.finrank ℤ (Additive (𝓞 (E i))ˣ) := by
    apply z462 (fun i => Additive (𝓞 (E i))ˣ) Finset.univ g
    intro x hx
    apply Subtype.ext
    apply Multiplicative.ofAdd.injective
    exact hi (Multiplicative.ofAdd x.val) (fun i => hg i x (hx i (Finset.mem_univ i)))
  have hk' := hk.trans (Finset.sum_le_sum (fun i _ => z748 (E i)))
  have hr : Module.finrank ℤ (LinearMap.range f) ≤ Fintype.card I := by
    simpa only [Module.finrank_pi] using
      (LinearMap.finrank_le_finrank_of_injective (LinearMap.range f).subtype_injective)
  have hc : Fintype.card I ≤ Z * ∑ i, Module.finrank ℚ (E i) := by
    simp only [I,Fintype.card_sigma,Fintype.card_fin,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hs i
  have he := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq,Module.finrank_pi,Fintype.card_fin] at he
  rw [Nat.succ_mul]
  exact he.symm.le.trans (Nat.add_le_add (hr.trans hc) hk')
end
section
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 1700000 in
theorem z436 {n : ℕ} (ρ : H →* z33 n) (v : Finset (z6 n))
    (hv : z93 ρ v) : ∃ D, z191 ρ v D := by
  classical
  obtain ⟨Z,hZ,hS⟩ := z411 (v.biUnion fun p => p.coeffs)
  refine ⟨Z+1,?_⟩
  intro m k E hE χ hj hi
  have (i : Fin k) : NumberField (E i) := { to_charZero := inferInstance, to_finiteDimensional := hE i }
  apply z746 (fun i => ↥(E i)) χ (fun i => z465 _ Z hZ) _ hi
  intro i
  obtain ⟨j,hji,hjs,hja⟩ := hj i
  obtain ⟨σ,hσ⟩ := z565 ρ v hv z386 (χ i) j hji hjs hja
  intro a
  have ha : IsAlgebraic ℚ (σ (χ i a)) :=
    isAlgebraic_iff_isIntegral.mpr (IsIntegral.map σ (Algebra.IsIntegral.isIntegral (R := ℚ) (χ i a).val))
  obtain ⟨l,hl⟩ := hS _ ha (hσ a)
  refine ⟨l,?_⟩
  have he : IsIntegral ℤ (σ ((Z : E i)^l * (χ i a).val)) := by
    rw [map_mul,map_pow,map_natCast]
    exact hl
  exact (isIntegral_algHom_iff (σ.restrictScalars ℤ) σ.injective).mp he
end
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 3600000 in
theorem z383 (rank : z123) {n : ℕ}
    (ρ : H →* z33 n) (v : Finset (z6 n)) (hv : z93 ρ v)
    (hs : z227 ρ v) (p : ℕ) (h : ∃ D, z191 ρ v D) :
    ∃ q : ℕ, ∀ C : ℕ, ∃ c : ℕ, ∀ N : ℕ, 0 < N →
      ∀ (r : ℕ) (ι : z2 r →* H), Function.Injective ι →
        (∀ l : ℕ, Fits ρ v (ball ι l) (C * N ^ p * (1 + l) ^ p)) →
        r ≤ c * N ^ q := by
  classical
  obtain ⟨D,hD⟩ := h
  obtain ⟨K,e,hK⟩ := rank (p+1)
  refine ⟨(p+p*p)*e,fun C => ⟨(D+1)*K*(z278 C p + 1)^e,?_⟩⟩
  intro N hN r ι hi hfit
  let t := z358 C p N
  let L := (p+1)*t
  let l := L-1
  obtain ⟨hL,hlt,hsize⟩ := z657 C p N hN
  let f := z92 ρ v ι
  let M := LinearMap.range f
  let g := f.rangeRestrict
  let U := cbU r 1
  let W := (U ^ L : Submodule ℚ (z34 r)).map g
  have hh := cbDim ρ v ι L _ (hfit L)
  have : Module.Finite ℚ W := hh.1
  obtain ⟨y,_,hy⟩ := cbPure (d := p+1) U g t hL W
    (fun x hx => ⟨x,hx,rfl⟩) (hh.2.trans_lt hlt)
  have hp : ∀ x ∈ U ^ (l+1), g x ∈ LinearMap.range (z71 U g y l) := by
    rw [show l+1 = L from Nat.sub_add_cancel hL]
    exact z766 U _ L g hy
  let E := z549 (cbF ρ v ι) f (z303 ρ v ι)
  have hE (a b) : E a (g b) = g (a*b) := Subtype.ext (z303 ρ v ι a b)
  let A : z1 (p+1) →ₐ[ℚ] Module.End ℚ M := E.comp (MvPolynomial.aeval y)
  let : Module (z1 (p+1)) M := Module.compHom M A.toRingHom
  let : SMul (z1 (p+1)) M := ⟨fun a x => A a x⟩
  have : IsScalarTower ℚ (z1 (p+1)) M := by
    apply IsScalarTower.of_algebraMap_smul
    intro c x
    change A (algebraMap ℚ _ c) x = _
    rw [A.commutes,Algebra.algebraMap_eq_smul_one]
    rfl
  have he (i) (x) : (MvPolynomial.X i : z1 (p+1)) • g x = g (y i * x) := by
    change E (MvPolynomial.aeval y (MvPolynomial.X i)) (g x) = _
    rw [MvPolynomial.aeval_X,hE]
  let T := cbT M E (z63 r) y (fun _ _ => rfl)
  have ht (a x) : T a (g x) = g (z63 r a * x) := hE _ x
  obtain ⟨s,hsm,u,hu⟩ := z687 g (by rintro ⟨x,z,rfl⟩; exact ⟨z,rfl⟩) T ht
    l y he hp _ (cbDim ρ v ι l _ (hfit l))
  obtain ⟨m,j,hj,hr,hf⟩ := hK s r M T u hu
  have hbound := z624 ρ v hv hs ι hi hD T
    (fun a x i => z370 ρ v ι a x.val i) j hj hr hf
  have hs1 : s+1 ≤ (z278 C p + 1) * N^(p+p*p) :=
    (Nat.add_le_add_right hsm 1).trans hsize
  calc
    r ≤ (D+1)*(K*(s+1)^e) := hbound
    _ ≤ (D+1)*(K*((z278 C p + 1) * N^(p+p*p))^e) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs1 _))
    _ = _ := by rw [mul_pow, pow_mul]; ring
theorem z320 (rank : z123) {n : ℕ}
    (ρ : H →* z33 n) (v : Finset (z6 n)) (hv : z93 ρ v)
    (hs : z227 ρ v) (p : ℕ) :
    ∃ q : ℕ, ∀ C : ℕ, ∃ c : ℕ, ∀ N : ℕ, 0 < N →
      ∀ (r : ℕ) (ι : z2 r →* H), Function.Injective ι →
        (∀ l : ℕ, Fits ρ v (ball ι l) (C * N ^ p * (1 + l) ^ p)) →
        r ≤ c * N ^ q := by
  exact z383 rank ρ v hv hs p (z436 ρ v hv)
theorem z471 {n : ℕ} {ρ : H →* z33 n} {v : Finset (z6 n)}
    {S : Set H} {x y : ℕ} (h : Fits ρ v S x) (hxy : x ≤ y) : Fits ρ v S y := by
  obtain ⟨W, hW, hdim, horb⟩ := h
  exact ⟨W, hW, hdim.trans hxy, horb⟩
theorem z336 (A C a N l p b : ℕ) (hN : 0 < N) :
    A * (C * (1 + a * N * l) ^ p) ^ b ≤
      A * C ^ b * (1 + a) ^ (p * b) * N ^ (p * b) * (1 + l) ^ (p * b) := by
  have h : 1 + a * N * l ≤ (1 + a) * N * (1 + l) := by
    calc
      _ ≤ N + a * N * l := Nat.add_le_add_right hN _
      _ ≤ N + a * N * l + (a * N + N * l) := Nat.le_add_right _ _
      _ = _ := by ring
  calc
    _ = A * C ^ b * (1 + a * N * l) ^ (p * b) := by
      simp only [mul_pow, pow_mul, mul_assoc]
    _ ≤ A * C ^ b * ((1 + a) * N * (1 + l)) ^ (p * b) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by simp only [mul_pow, mul_assoc]
theorem not_main : ¬ (type_of% @OMA.S_mo_2502.main) := by
  intro universal
  obtain ⟨n, f, hf⟩ := universal 2 3
  obtain ⟨v, hv, hs⟩ := z293 n f hf
  obtain ⟨b, hb, D, hD, A, hA⟩ := z451 (z228 f) v hv
  obtain ⟨K, hK, t, p, θ, paths⟩ := z472 b hb D hD
  obtain ⟨q, ranks⟩ := z320 z490 (z228 f) v hv hs (p * b)
  obtain ⟨letters, B, a, N₀, returns⟩ := z437 K hK t θ (q + 1)
  obtain ⟨C, hC⟩ := paths letters B
  obtain ⟨c, hc⟩ := ranks (A * C ^ b * (1 + a) ^ (p * b))
  let N := N₀ + c + 1
  have hN : 0 < N := Nat.succ_pos _
  have hlarge : N₀ ≤ N := by unfold N; omega
  have hcN : c < N := by unfold N; omega
  obtain ⟨r, ι, hi, hr, hball⟩ := returns N hlarge
  have hup : r ≤ c * N ^ q := by
    apply hc N hN r ι hi
    intro l
    refine z471 (hA (ball ι l) (C * (1 + a * N * l) ^ p) ?_)
      (z336 A C a N l p b hN)
    exact fun g hg => hC _ g (hball l g hg)
  have hlt : c * N ^ q < N ^ (q + 1) := by
    rw [pow_succ, mul_comm (N ^ q)]
    exact Nat.mul_lt_mul_of_pos_right hcN (Nat.pow_pos hN)
  exact (not_lt_of_ge (hr.trans hup)) hlt
end
end OMA.S_mo_2502

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_2502.main) := OMA.S_mo_2502.not_main
