import OMAStatements.S_oeis_a085495

-- Credit: @Hilbert-1205
-- A085495. Bound maximal finite determinant-one groups by half the
-- signed permutation order, even in the exceptional dimensions.
open Matrix OMA.S_oeis_a085495
namespace OMA.R_oeis_a085495_R3

lemma signed (n : ℕ) : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧
    Nat.card K = 2 ^ n * n.factorial := by
  let M (b : Fin n → Bool) (p : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => if p i = j then (if b i then -1 else 1) else 0
  have mul (b c : Fin n → Bool) (p q : Equiv.Perm (Fin n)) :
      M b p * M c q = M (fun i => xor (b i) (c (p i))) (p.trans q) := by
    ext i j
    simp only [Matrix.mul_apply, M, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Equiv.trans_apply]
    by_cases hb : b i = true <;> by_cases hc : c (p i) = true <;>
      by_cases e : q (p i) = j <;> simp [hb,hc,e]
  have one : M (fun _ => false) (Equiv.refl _) = 1 := by
    ext i j
    simp [M, Matrix.one_apply]
  let U (b : Fin n → Bool) (p : Equiv.Perm (Fin n)) : GL (Fin n) ℚ :=
    ⟨M b p, M (b ∘ p.symm) p.symm, by
      rw [mul]
      simpa [Function.comp_def] using one, by
      rw [mul]
      simpa [Function.comp_def] using one⟩
  let f : (Fin n → Bool) × Equiv.Perm (Fin n) → GL (Fin n) ℚ := fun x => U x.1 x.2
  let K : Subgroup (GL (Fin n) ℚ) := {
    carrier := Set.range f
    one_mem' := ⟨⟨fun _ => false, Equiv.refl _⟩, Units.ext one⟩
    mul_mem' := by
      rintro _ _ ⟨⟨b,p⟩, rfl⟩ ⟨⟨c,q⟩,rfl⟩
      exact ⟨⟨_,_⟩, Units.ext (mul b c p q).symm⟩
    inv_mem' := by
      rintro _ ⟨⟨b,p⟩, rfl⟩
      exact ⟨⟨b ∘ p.symm,p.symm⟩, Units.ext rfl⟩ }
  have inj : Function.Injective f := by
    rintro ⟨b,p⟩ ⟨c,q⟩ eq
    have e (i : Fin n) : M b p i (p i) = M c q i (p i) :=
      congrArg (fun u : GL (Fin n) ℚ => u.val i (p i)) eq
    have pq : q = p := by
      apply Equiv.ext
      intro i
      by_contra h
      have hi := e i
      cases hb : b i <;> simp [M,h,hb] at hi
    subst q
    have bc : b = c := by
      funext i
      have hi := e i
      cases hb : b i <;> cases hc : c i <;> first | rfl | norm_num [M,hb,hc] at hi
    rw [bc]
  refine ⟨K, show Finite (Set.range f) from Set.finite_range f, ?_⟩
  change Nat.card (Set.range f) = _
  rw [Nat.card_range_of_injective inj, Nat.card_prod, Nat.card_fun, Nat.card_perm]
  simp

lemma fac (a b : ℕ) : a.factorial * b.factorial ≤ (a+b).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

lemma wreath (a : ℕ) (ha : 1 ≤ a) (t : ℕ) :
    a.factorial ^ t * t.factorial ≤ (a*t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [pow_succ, Nat.factorial_succ t, Nat.mul_succ (b+1) t, ← Nat.add_assoc,
      Nat.factorial_succ ((b+1)*t+b), Nat.factorial_succ b]
    have h : (b+1)*(t+1) = (b+1)*t+b+1 := by ring
    calc
      _ = (b+1)*(t+1)*(((b+1).factorial ^ t * t.factorial)*b.factorial) := by rw [Nat.factorial_succ b]; ring
      _ ≤ _ := by
        rw [h]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ ih).trans (fac _ _))

lemma growth {n : ℕ} (hn : 12 ≤ n) :
    16 * n^2 ≤ 2^n ∧ 4*72*(n+1) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 n]
    constructor <;> nlinarith [ih.1, ih.2]

lemma block_bound {n d t g z j : ℕ} (hn : 12 ≤ n) (hd : 0 < d) (ht : 0 < t)
    (size : d*t ≤ n) (half : d = n ∨ 2*d ≤ n)
    (center : z ≤ 2*n^2) (whole : d = n → z ≤ 2)
    (ord : g ≤ t.factorial * z * j)
    (line : d = 1 → j ≤ 1)
    (general : j ≤ 1296 * (d+1).factorial)
    (large : 12 ≤ d → j ≤ 72 * (d+1).factorial) :
    2*g ≤ 2^n * n.factorial := by
  obtain ⟨g1,g2⟩ := growth hn
  apply (Nat.mul_le_mul_left 2 ord).trans
  rcases half with rfl | half
  · have eq : t = 1 := by nlinarith
    subst t
    have l := large hn
    rw [Nat.factorial_succ] at l
    calc
      _ ≤ 2 * ((1 : ℕ).factorial * 2 * (72 * ((d+1)*d.factorial))) := by
        gcongr
        exact whole rfl
      _ = 4 * 72 * (d+1) * d.factorial := by rw [Nat.factorial_one]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ g2
  by_cases h1 : d = 1
  · have tl : t ≤ n := by simpa [h1] using size
    calc
      _ ≤ 2 * (n.factorial * (2*n^2) * 1) := by
        gcongr
        exact line h1
      _ = 4*n^2*n.factorial := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have sum : t + (d+1) ≤ n-3 := by
    have h : 2 ≤ d := by omega
    by_cases u : t = 1
    · omega
    have v : 2 ≤ t := by omega
    nlinarith [Nat.sub_add_cancel (show 3 ≤ n by omega),
      mul_nonneg (show (0:ℤ) ≤ (d:ℤ)-2 by omega) (show (0:ℤ) ≤ (t:ℤ)-2 by omega)]
  have f := (fac t (d+1)).trans (Nat.factorial_le sum)
  have hprod : 1296 ≤ (n-2)*(n-1)*n := by
    calc
      1296 ≤ 10*11*12 := by decide
      _ ≤ _ := by gcongr <;> omega
  have hnfac : (n-2)*(n-1)*n*(n-3).factorial = n.factorial := by
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [e, Nat.add_comm 3 k]
    simp only [Nat.add_sub_cancel, show k+3-2=k+1 by omega, show k+3-1=k+2 by omega]
    rw [Nat.factorial_succ (k+2), Nat.factorial_succ (k+1), Nat.factorial_succ k]
    ring
  calc
    _ ≤ 2 * (t.factorial * (2*n^2) * (1296*(d+1).factorial)) := by gcongr
    _ = 4*n^2 * 1296 * (t.factorial * (d+1).factorial) := by ring
    _ ≤ 2^n * ((n-2)*(n-1)*n) * (n-3).factorial :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hprod) f
    _ = _ := by rw [mul_assoc, hnfac]

/-- Small-degree input for irreducible groups maximal by inclusion.
See GAP Reference Manual §50.7 (IMF), Z-classes through degree 11.
Among the 97 representatives in degrees 2,4,6,8,10, all but 12 have a
generator of determinant -1. The largest remaining order is 28800. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 11 →
  ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →
  (∀ x : G, GeneralLinearGroup.det x.val = 1) →
  (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →
  (∀ W : Submodule ℚ (Fin n → ℚ),
    (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
  (n = 8 ∨ n = 10) ∧ Nat.card G ≤ 28800

/-- Rational splitting for reducible groups or groups failing the fixed-vector test. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →
  (∀ x : G, GeneralLinearGroup.det x.val = 1) →
  (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →
  ¬ ((∀ W : Submodule ℚ (Fin n → ℚ),
    (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ N : Subgroup G, N.Normal → ∀ L : Subgroup N, L.Normal →
    ∀ v : Fin n → ℚ, v ≠ 0 → (∀ x : L, x.val.val.val.val.mulVec v = v) → L = ⊥)) →
  ∃ a : ℕ, 0 < a ∧ a < n ∧ ∃ A : Subgroup (GL (Fin a) ℚ), Finite A ∧
    (∀ x : A, GeneralLinearGroup.det x.val = 1) ∧
    (∀ K : Subgroup (GL (Fin a) ℚ), Finite K → ¬ A < K) ∧
    ((∃ b : ℕ, 0 < b ∧ a+b=n ∧ ∃ B : Subgroup (GL (Fin b) ℚ), Finite B ∧
      (∀ x : B, GeneralLinearGroup.det x.val = 1) ∧
      (∀ K : Subgroup (GL (Fin b) ℚ), Finite K → ¬ B < K) ∧
      Nat.card G = Nat.card A * Nat.card B) ∨
     (∃ t : ℕ, 0 < t ∧ a*t=n ∧ Nat.card G = Nat.card A ^ t * t.factorial))

/-- Restriction of the block kernel to one complex block is faithful.
The scalar part is cyclic, with order bounded by the cyclotomic degree. -/
def H3 : Prop := ∀ n : ℕ, 12 ≤ n →
  ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →
  (∀ N : Subgroup G, N.Normal → ∀ L : Subgroup N, L.Normal →
    ∀ v : Fin n → ℚ, v ≠ 0 → (∀ x : L, x.val.val.val.val.mulVec v = v) → L = ⊥) →
  ∃ d t z : ℕ, 0 < d ∧ 0 < t ∧ d*t ≤ n ∧ (d = n ∨ 2*d ≤ n) ∧
    z ≤ 2*n^2 ∧ (d = n → z ≤ 2) ∧
    ∃ P : Subgroup (GL (Fin d) ℂ), Finite P ∧
      (∀ S : Set (Submodule ℂ (Fin d → ℂ)), S.Nonempty →
        (∀ W ∈ S, W ≠ ⊥ ∧ Disjoint W (sSup (S \ {W}))) →
        (∀ g : P, ∀ W ∈ S, W.map g.val.val.mulVecLin ∈ S) → S = {⊤}) ∧
      Nat.card G ≤ t.factorial * z * (Subgroup.center P).index

/-- A numerical consequence of M. J. Collins, Bounds for finite primitive
complex linear groups, J. Algebra 319 (2008), Theorem A, doi:10.1016/j.jalgebra.2005.11.042.
The subspace condition expresses irreducibility and primitivity together. -/
def H4 : Prop := ∀ d : ℕ, 0 < d → ∀ P : Subgroup (GL (Fin d) ℂ), Finite P →
  (∀ S : Set (Submodule ℂ (Fin d → ℂ)), S.Nonempty →
    (∀ W ∈ S, W ≠ ⊥ ∧ Disjoint W (sSup (S \ {W}))) →
    (∀ g : P, ∀ W ∈ S, W.map g.val.val.mulVecLin ∈ S) → S = {⊤}) →
  (d = 1 → (Subgroup.center P).index ≤ 1) ∧
  (Subgroup.center P).index ≤ 1296 * (d+1).factorial ∧
  (12 ≤ d → (Subgroup.center P).index ≤ 72 * (d+1).factorial)

lemma maximal_bound (low : H1) (splitQ : H2) (blocks : H3) (collins : H4)
    (n : ℕ) (hn : 0 < n) (G : Subgroup (GL (Fin n) ℚ)) (finite : Finite G)
    (detG : ∀ x : G, GeneralLinearGroup.det x.val = 1)
    (maxG : ∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) :
    2 * Nat.card G ≤ 2^n * n.factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases good : (∀ W : Submodule ℚ (Fin n → ℚ),
        (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) ∧
        (∀ N : Subgroup G, N.Normal → ∀ L : Subgroup N, L.Normal →
        ∀ v : Fin n → ℚ, v ≠ 0 → (∀ x : L, x.val.val.val.val.mulVec v = v) → L = ⊥)
    · by_cases small : n ≤ 11
      · obtain ⟨dims,bound⟩ := low n hn small G finite detG maxG good.1
        apply (Nat.mul_le_mul_left 2 bound).trans
        rcases dims with rfl | rfl <;> decide
      have big : 12 ≤ n := by omega
      obtain ⟨d,t,z,hd,ht,sz,half,ctr,whole,P,fp,prim,ord⟩ := blocks n big G finite good.2
      obtain ⟨line,gen,large⟩ := collins d hd P fp prim
      exact block_bound big hd ht sz half ctr whole ord line gen large
    obtain ⟨a,ha,lt,A,fA,dA,mA,hcases⟩ := splitQ n hn G finite detG maxG good
    have ia := ih a lt ha A fA dA mA
    rcases hcases with ⟨b,hb,e,B,fB,dB,mB,o⟩ | ⟨t,ht,e,o⟩
    · have ib := ih b (by omega) hb B fB dB mB
      rw [o, ← e, pow_add, ← mul_assoc]
      calc
        _ ≤ (2^a * a.factorial)*(2^b * b.factorial) := Nat.mul_le_mul ia (by omega)
        _ = 2^a * 2^b * (a.factorial * b.factorial) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (fac a b)
    · rw [o, ← e, pow_mul, ← mul_assoc]
      have hp : 2 ≤ 2^t := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
      calc
        _ ≤ (2 * Nat.card A)^t * t.factorial := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
        _ ≤ (2^a * a.factorial)^t * t.factorial := by gcongr
        _ = (2^a)^t * (a.factorial^t * t.factorial) := by rw [mul_pow, mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (wreath a ha t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a085495.R1.H2.R1.lean (via LTS Wiki)
private theorem proper_double {G : Type*} [Group G] {H K : Subgroup G}
    [Finite K] (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have lt : Nat.card H < Nat.card K := by
    change Nat.card ↥(H : Set G) < Nat.card ↥(K : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (show (H : Set G) ⊂ (K : Set G) from h) (Set.toFinite _)
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le h.le
  have two : 2 ≤ j := by
    by_contra! lesser
    interval_cases j <;> simp_all
  rw [hj, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ two


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a085495.R2.lean (via LTS Wiki)
-- Determinant and supremum arguments by @notswizz and @nixhound.
variable {n : ℕ}

theorem units_rat_torsion (x : ℚˣ) (m : ℕ) (hm : m ≠ 0) (hx : x ^ m = 1) : x = 1 ∨ x = -1 := by
  have h1 : ((x : ℚ)) ^ m = 1 := by
    have := congrArg Units.val hx; simpa using this
  have h2 : |(x : ℚ)| ^ m = 1 := by rw [← abs_pow, h1, abs_one]
  have h3 : |(x : ℚ)| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm).mp h2
  rcases abs_eq (zero_le_one) |>.mp h3 with h | h
  · left; ext; simpa using h
  · right; ext; simpa using h

theorem halve (H : Subgroup (GL (Fin n) ℚ)) [Finite H] :
    ∃ K : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite K ∧ Nat.card H ≤ 2 * Nat.card K := by
  set d : H →* ℚˣ := GeneralLinearGroup.det.comp H.subtype with hd
  have hr : Nat.card d.range ≤ 2 := by
    have hsub : (d.range : Set ℚˣ) ⊆ {1, -1} := by
      rintro _ ⟨h, rfl⟩
      have hm : Nat.card H ≠ 0 := Nat.card_pos.ne'
      have : (d h) ^ Nat.card H = 1 := by
        rw [← map_pow, pow_card_eq_one', map_one]
      rcases units_rat_torsion _ _ hm this with h1 | h1 <;> simp [h1]
    calc Nat.card d.range = (d.range : Set ℚˣ).ncard := (Nat.card_coe_set_eq _)
      _ ≤ ({1, -1} : Set ℚˣ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
        rw [Set.ncard_pair (by decide)]
  have e : d.ker ≃ H.comap SpecialLinearGroup.toGL :=
    { toFun := fun h => ⟨⟨h.1.1.1, by
          have := h.2
          rw [MonoidHom.mem_ker] at this
          have := congrArg Units.val this
          simpa [hd] using this⟩, by
          show SpecialLinearGroup.toGL _ ∈ H
          convert h.1.2 using 1
          exact Units.ext rfl⟩
      invFun := fun s => ⟨⟨SpecialLinearGroup.toGL s.1, s.2⟩, by
          rw [MonoidHom.mem_ker]; ext; simp [hd]⟩
      left_inv := fun h => Subtype.ext (Subtype.ext (Units.ext rfl))
      right_inv := fun s => Subtype.ext (Subtype.ext rfl) }
  refine ⟨H.comap SpecialLinearGroup.toGL, ?_, ?_⟩
  · exact Finite.of_equiv _ e
  · rw [← Nat.card_congr e, Subgroup.card_eq_card_quotient_mul_card_subgroup d.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange d).toEquiv]
    exact Nat.mul_le_mul_right _ hr

lemma compare_orders (cover : ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K) :
    2 * maxSL n = maxGL n := by
  set A := {k | ∃ H : Subgroup (GL (Fin n) ℚ), Finite H ∧ Nat.card H = k} with hAdef
  set B := {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}
    with hBdef
  have hBA : ∀ k ∈ B, ∃ a ∈ A, 2*k ≤ a := by
    rintro _ ⟨H,hH,rfl⟩
    obtain ⟨K,hK,le⟩ := cover H hH
    exact ⟨_,⟨K,hK,rfl⟩,le⟩
  have hAB : ∀ k ∈ A, ∃ j ∈ B, k ≤ 2 * j := by
    rintro _ ⟨H, hH, rfl⟩
    obtain ⟨K, hK, hle⟩ := halve H
    exact ⟨_, ⟨K, hK, rfl⟩, hle⟩
  have hA1 : A.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  have hB1 : B.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  show 2 * sSup B = sSup A
  by_cases hBb : BddAbove B
  · obtain ⟨b, hb⟩ := hBb
    have hAb : BddAbove A := by
      refine ⟨2 * b, fun k hk => ?_⟩
      obtain ⟨j, hj, hkj⟩ := hAB k hk
      exact hkj.trans (Nat.mul_le_mul_left 2 (hb hj))
    have hBb' : BddAbove B := ⟨b, hb⟩
    apply le_antisymm
    · obtain ⟨a,ha,le⟩ := hBA _ (Nat.sSup_mem hB1 hBb')
      exact le.trans (le_csSup hAb ha)
    · obtain ⟨j, hj, hkj⟩ := hAB _ (Nat.sSup_mem hA1 hAb)
      exact hkj.trans (Nat.mul_le_mul_left 2 (le_csSup hBb' hj))
  · have hAb : ¬ BddAbove A := by
      rintro ⟨a, ha⟩
      apply hBb
      refine ⟨a,fun k hk => ?_⟩
      obtain ⟨j,hj,le⟩ := hBA k hk
      exact (show k ≤ 2*k by omega).trans (le.trans (ha hj))
    rw [csSup_of_not_bddAbove hBb, csSup_of_not_bddAbove hAb, csSup_empty]
    simp

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a085495.main := by
  intro low splitQ blocks collins n hn
  apply compare_orders
  intro H fH
  let G := H.map SpecialLinearGroup.toGL
  have size : Nat.card G = Nat.card H :=
    Subgroup.card_map_of_injective SpecialLinearGroup.toGL_injective
  have fg : Finite G := Finite.of_equiv H
    (H.equivMapOfInjective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective).toEquiv
  rw [← size]
  by_cases ex : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ G < K
  · obtain ⟨K,fK,lt⟩ := ex
    exact ⟨K,fK,proper_double lt⟩
  have detG : ∀ x : G, GeneralLinearGroup.det x.val = 1 := by
    rintro ⟨_,y,_,rfl⟩
    ext
    simp
  obtain ⟨K,fK,ord⟩ := signed n
  refine ⟨K,fK,?_⟩
  rw [ord]
  exact maximal_bound low splitQ blocks collins n hn G fg detG
    (fun L fL lt => ex ⟨L,fL,lt⟩)

end OMA.R_oeis_a085495_R3
