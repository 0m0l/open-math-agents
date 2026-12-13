import OMAStatements.S_oeis_a269905

namespace OMA.A269905

open OMA.S_oeis_a269905

def Magic (n : ℕ) : Prop :=
  ∃ e : Fin n × Fin n ≃ Fin (n * n), ∃ S, HasMagicSum (fun i j => ((e (i, j)) : ℕ)) S

theorem affine {n : ℕ} (e : Fin n × Fin n ≃ Fin (n * n)) (S x d : ℕ)
    (h : HasMagicSum (fun i j => ((e (i, j)) : ℕ)) S) :
    HasMagicSum (fun i j => x + (e (i, j)).val * d) (n * x + S * d) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1 i]; simp
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, h2 j]; simp
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, h3]; simp
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, h4]; simp

theorem primes_ap (hD : DicksonConjecture) (N : ℕ) :
    ∃ x d : ℕ, 0 < d ∧ ∀ k : Fin N, (x + k.val * d).Prime := by
  have hDpos : 0 < N.factorial := Nat.factorial_pos N
  have hadm : ∀ p : ℕ, p.Prime → ∃ t : ℤ,
      ¬ ((p : ℤ) ∣ ∏ i : Fin N, ((1 : ℤ) * t + ((i.val * N.factorial : ℕ) : ℤ))) := by
    intro p hp
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hpN : p ≤ N
    · refine ⟨1, fun hdvd => ?_⟩
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpz _).mp hdvd
      have hpD : (p : ℤ) ∣ ((i.val * N.factorial : ℕ) : ℤ) := by
        exact_mod_cast Dvd.dvd.mul_left (Nat.dvd_factorial hp.pos hpN) _
      have h1 : (p : ℤ) ∣ 1 := by
        have := dvd_sub hi hpD
        simpa using this
      have h2 : p ∣ 1 := by exact_mod_cast h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    · push Not at hpN
      refine ⟨-((N * N.factorial : ℕ) : ℤ), fun hdvd => ?_⟩
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpz _).mp hdvd
      have hiN := i.isLt
      have heq : (1 : ℤ) * -((N * N.factorial : ℕ) : ℤ) + ((i.val * N.factorial : ℕ) : ℤ)
          = -(((N - i.val) * N.factorial : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hiN.le]; ring
      rw [heq, dvd_neg] at hi
      have hi' : p ∣ (N - i.val) * N.factorial := by exact_mod_cast hi
      rcases (Nat.Prime.dvd_mul hp).mp hi' with h | h
      · have := Nat.le_of_dvd (by omega) h; omega
      · rw [Nat.Prime.dvd_factorial hp] at h; omega
  have hinf := hD N (fun _ => 1) (fun i => ((i.val * N.factorial : ℕ) : ℤ)) (fun _ => one_pos) hadm
  obtain ⟨t, ht0, ht⟩ := hinf.nonempty
  refine ⟨t, N.factorial, hDpos, fun k => ?_⟩
  have := ht k
  simp only [one_mul] at this
  rwa [← Nat.cast_add, Int.toNat_natCast] at this

/-! ## Balanced lines -/

def Bal (n : ℕ) (f : Fin n → Fin n) : Prop :=
  ∃ τ : Equiv.Perm (Fin n), ∀ t, (f (τ t)).val + (f t).val = n - 1

theorem bal_two {n : ℕ} {f : Fin n → Fin n} (hf : Bal n f) :
    2 * ∑ t, (f t).val = n * (n - 1) := by
  obtain ⟨τ, h⟩ := hf
  have h1 : ∑ t, (f (τ t)).val = ∑ t, (f t).val := Equiv.sum_comp τ (fun t => (f t).val)
  calc 2 * ∑ t, (f t).val = ∑ t, ((f (τ t)).val + (f t).val) := by
        rw [Finset.sum_add_distrib, h1]; ring
    _ = n * (n - 1) := by simp [h]

theorem bal_inj {n : ℕ} {f : Fin n → Fin n} (hf : Function.Injective f) : Bal n f := by
  have hb := Finite.injective_iff_bijective.mp hf
  let π := Equiv.ofBijective f hb
  refine ⟨(π.trans Fin.revPerm).trans π.symm, fun t => ?_⟩
  have h1 : f (π.symm (Fin.rev (f t))) = Fin.rev (f t) := π.apply_symm_apply _
  show (f (π.symm (Fin.rev (f t)))).val + (f t).val = n - 1
  rw [h1, Fin.val_rev]
  have := (f t).isLt
  omega

theorem bal_const {n : ℕ} (c : Fin n) (hc : 2 * c.val = n - 1) : Bal n (fun _ => c) :=
  ⟨1, fun _ => by show c.val + c.val = n - 1; omega⟩

theorem digit_magic {n : ℕ} (σ : Fin n × Fin n ≃ Fin n × Fin n)
    (hrow : ∀ i, Bal n (fun t => (σ (i, t)).1) ∧ Bal n (fun t => (σ (i, t)).2))
    (hcol : ∀ j, Bal n (fun t => (σ (t, j)).1) ∧ Bal n (fun t => (σ (t, j)).2))
    (hdiag : Bal n (fun t => (σ (t, t)).1) ∧ Bal n (fun t => (σ (t, t)).2))
    (hanti : Bal n (fun t => (σ (t, t.rev)).1) ∧ Bal n (fun t => (σ (t, t.rev)).2)) :
    Magic n := by
  have key : ∀ g : Fin n → Fin n × Fin n, Bal n (fun t => (σ (g t)).1) →
      Bal n (fun t => (σ (g t)).2) →
      ∑ t, ((σ.trans finProdFinEquiv) (g t)).val = n * (n - 1) * (n + 1) / 2 := by
    intro g h1 h2
    have e1 := bal_two h1
    have e2 := bal_two h2
    simp only [Equiv.trans_apply, finProdFinEquiv_apply_val]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    generalize ∑ t, (σ (g t)).1.val = B at e1 ⊢
    generalize ∑ t, (σ (g t)).2.val = A at e2 ⊢
    have h3 : n * (n - 1) * (n + 1) = 2 * (A + n * B) := by
      rw [show 2 * (A + n * B) = 2 * A + n * (2 * B) by ring, e1, e2]; ring
    rw [h3, Nat.mul_div_cancel_left _ two_pos]
  exact ⟨σ.trans finProdFinEquiv, _, fun i => key _ (hrow i).1 (hrow i).2,
    fun j => key _ (hcol j).1 (hcol j).2, key _ hdiag.1 hdiag.2, key _ hanti.1 hanti.2⟩

/-! ## Odd order -/

theorem mod_cases {x n : ℕ} (hx : x < 2 * n) : (x % n = x ∧ x < n) ∨ (x % n = x - n ∧ n ≤ x) := by
  rcases Nat.lt_or_ge x n with h | h
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    refine ⟨?_, h⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show x - n < n by omega)]

theorem dbl_inj {h : ℕ} {a b : Fin (2 * h + 1)} (hab : a + a = b + b) : a = b := by
  have hv := congrArg Fin.val hab
  simp only [Fin.val_add] at hv
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  rcases mod_cases (x := a.val + a.val) (n := 2 * h + 1) (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases mod_cases (x := b.val + b.val) (n := 2 * h + 1) (by omega) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  omega

theorem add_rev_eq {n : ℕ} [NeZero n] (t : Fin n) :
    t + t.rev = ⟨n - 1, by have := NeZero.pos n; omega⟩ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_rev]
  have := t.isLt
  rw [show t.val + (n - (t.val + 1)) = n - 1 by omega]
  exact Nat.mod_eq_of_lt (by omega)

def oddF (h : ℕ) (p : Fin (2 * h + 1) × Fin (2 * h + 1)) : Fin (2 * h + 1) × Fin (2 * h + 1) :=
  (p.1 + p.2 + ⟨(h + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩, p.1 - p.2 + ⟨h, by omega⟩)

theorem oddF_inj (h : ℕ) : Function.Injective (oddF h) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ hE
  simp only [oddF, Prod.mk.injEq, add_left_inj] at hE
  obtain ⟨h1, h2⟩ := hE
  have h3 : i + i = i' + i' := by
    calc i + i = (i + j) + (i - j) := by abel
      _ = (i' + j') + (i' - j') := by rw [h1, h2]
      _ = i' + i' := by abel
  have := dbl_inj h3
  subst this
  simp_all

theorem magic_odd (h : ℕ) (hh : 1 ≤ h) : Magic (2 * h + 1) := by
  apply digit_magic (Equiv.ofBijective (oddF h) (Finite.injective_iff_bijective.mp (oddF_inj h)))
  · intro i
    constructor
    · apply bal_inj; intro a b hab; simpa [oddF] using hab
    · apply bal_inj; intro a b hab; simpa [oddF] using hab
  · intro j
    constructor
    · apply bal_inj; intro a b hab; simpa [oddF] using hab
    · apply bal_inj; intro a b hab; simpa [oddF] using hab
  · constructor
    · apply bal_inj; intro a b hab; exact dbl_inj (by simpa [oddF] using hab)
    · have : (fun t : Fin (2 * h + 1) =>
          ((Equiv.ofBijective (oddF h) (Finite.injective_iff_bijective.mp (oddF_inj h))) (t, t)).2)
          = fun _ => ⟨h, by omega⟩ := by
        funext t; simp [oddF]
      rw [this]
      exact bal_const _ (by simp)
  · constructor
    · have : (fun t : Fin (2 * h + 1) =>
          ((Equiv.ofBijective (oddF h) (Finite.injective_iff_bijective.mp (oddF_inj h))) (t, t.rev)).1)
          = fun _ => ⟨h, by omega⟩ := by
        funext t
        simp only [Equiv.ofBijective_apply, oddF]
        rw [add_rev_eq]
        apply Fin.ext
        rw [Fin.val_add]
        simp only
        rw [Nat.mod_eq_of_lt (show h + 1 < 2 * h + 1 by omega),
          show 2 * h + 1 - 1 + (h + 1) = h + (2 * h + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show h < 2 * h + 1 by omega)]
      rw [this]
      exact bal_const _ (by simp)
    · apply bal_inj
      intro a b hab
      simp only [Equiv.ofBijective_apply, oddF, add_left_inj] at hab
      have ha := eq_sub_of_add_eq' (add_rev_eq a)
      have hb := eq_sub_of_add_eq' (add_rev_eq b)
      rw [ha, hb] at hab
      apply dbl_inj
      calc a + a = a - (⟨2 * h + 1 - 1, by omega⟩ - a) + ⟨2 * h + 1 - 1, by omega⟩ := by abel
        _ = b - (⟨2 * h + 1 - 1, by omega⟩ - b) + ⟨2 * h + 1 - 1, by omega⟩ := by rw [hab]
        _ = b + b := by abel

/-! ## Doubly even order -/

def dq (m : ℕ) (t : Fin (4 * m)) : Bool := decide (t.val < m ∨ 3 * m ≤ t.val)

def dσf (m : ℕ) (p : Fin (4 * m) × Fin (4 * m)) : Fin (4 * m) × Fin (4 * m) :=
  if dq m p.1 = dq m p.2 then (p.1.rev, p.2.rev) else p

def dτf (m : ℕ) (t : Fin (4 * m)) : Fin (4 * m) :=
  ⟨if t.val < 2 * m then t.val + 2 * m else t.val - 2 * m, by have := t.isLt; split_ifs <;> omega⟩

theorem dq_rev (m : ℕ) (t : Fin (4 * m)) : dq m t.rev = dq m t := by
  have := t.isLt
  simp only [dq, Fin.val_rev, decide_eq_decide]
  omega

theorem dq_τ (m : ℕ) (t : Fin (4 * m)) : dq m (dτf m t) = !dq m t := by
  have := t.isLt
  have hv : (dτf m t).val = if t.val < 2 * m then t.val + 2 * m else t.val - 2 * m := rfl
  unfold dq
  rw [hv]
  by_cases h1 : t.val < 2 * m
  · rw [if_pos h1]
    by_cases h2 : t.val < m
    · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
  · rw [if_neg h1]
    by_cases h2 : 3 * m ≤ t.val
    · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl

theorem dτ_inv (m : ℕ) : Function.Involutive (dτf m) := by
  intro t
  have := t.isLt
  apply Fin.ext
  simp only [dτf]
  split_ifs <;> omega

theorem dσ_inv (m : ℕ) : Function.Involutive (dσf m) := by
  rintro ⟨i, j⟩
  by_cases h : dq m i = dq m j
  · simp [dσf, h, dq_rev]
  · simp [dσf, h]

theorem magic_de (m : ℕ) (hm : 1 ≤ m) : Magic (4 * m) := by
  have hrev : ∀ x : Fin (4 * m), (x.rev).val + x.val = 4 * m - 1 := by
    intro x; have := x.isLt; rw [Fin.val_rev]; omega
  have hrev' : ∀ x : Fin (4 * m), x.val + (x.rev).val = 4 * m - 1 := by
    intro x; have := hrev x; omega
  let τ : Equiv.Perm (Fin (4 * m)) := Function.Involutive.toPerm _ (dτ_inv m)
  apply digit_magic (Function.Involutive.toPerm _ (dσ_inv m))
  · intro i
    have := i.isLt
    constructor
    · refine ⟨τ, fun t => ?_⟩
      show (dσf m (i, dτf m t)).1.val + (dσf m (i, t)).1.val = 4 * m - 1
      simp only [dσf, dq_τ]
      cases dq m i <;> cases dq m t <;> simp [Fin.val_rev] <;> omega
    · refine ⟨Fin.revPerm, fun t => ?_⟩
      show (dσf m (i, t.rev)).2.val + (dσf m (i, t)).2.val = 4 * m - 1
      simp only [dσf, dq_rev, Fin.rev_rev]
      have := t.isLt; split_ifs <;> simp [Fin.val_rev] <;> omega
  · intro j
    have := j.isLt
    constructor
    · refine ⟨Fin.revPerm, fun t => ?_⟩
      show (dσf m (t.rev, j)).1.val + (dσf m (t, j)).1.val = 4 * m - 1
      simp only [dσf, dq_rev, Fin.rev_rev]
      have := t.isLt; split_ifs <;> simp [Fin.val_rev] <;> omega
    · refine ⟨τ, fun t => ?_⟩
      show (dσf m (dτf m t, j)).2.val + (dσf m (t, j)).2.val = 4 * m - 1
      simp only [dσf, dq_τ]
      cases dq m j <;> cases dq m t <;> simp [Fin.val_rev] <;> omega
  · constructor
    · apply bal_inj; intro a b hab; simpa [dσf] using hab
    · apply bal_inj; intro a b hab; simpa [dσf] using hab
  · constructor
    · apply bal_inj; intro a b hab; simpa [dσf, dq_rev] using hab
    · apply bal_inj; intro a b hab; simpa [dσf, dq_rev] using hab

/-! ## Singly even order -/

def Pm : Fin 3 → Fin 2 → Fin 2 → Fin 4 :=
  ![![![3, 0], ![1, 2]], ![![0, 3], ![1, 2]], ![![0, 3], ![2, 1]]]

theorem Pm_inj (t : Fin 3) : Function.Injective (fun q : Fin 2 × Fin 2 => Pm t q.1 q.2) := by
  revert t; decide

noncomputable def Pe (t : Fin 3) : Fin 2 × Fin 2 ≃ Fin 4 :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Pm_inj t, by simp⟩)

theorem Pm_row : ∀ t b, (Pm t b 0).val + (Pm t b 1).val = 3 := by decide

def tri (A B : ℕ) (x : ℕ) : Fin 3 := if x < A then 0 else if x < B then 1 else 2

theorem count3 (k A B : ℕ) (hAB : A ≤ B) (hBk : B ≤ k) (g : Fin 3 → ℕ) :
    ∑ a : Fin k, g (tri A B a.val) = A * g 0 + (B - A) * g 1 + (k - B) * g 2 := by
  refine (Fin.sum_univ_eq_sum_range (fun x => g (tri A B x)) k).trans ?_
  obtain ⟨u, rfl⟩ : ∃ u, B = A + u := ⟨B - A, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, k = A + u + v := ⟨k - (A + u), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∑ x ∈ Finset.range A, g (tri A (A + u) x) = A * g 0 := by
    rw [Finset.sum_congr rfl (g := fun _ => g 0) (fun x hx => by
      have := Finset.mem_range.mp hx; rw [tri, if_pos this])]
    simp
  have e2 : ∑ x ∈ Finset.range u, g (tri A (A + u) (A + x)) = u * g 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => g 1) (fun x hx => by
      have := Finset.mem_range.mp hx; rw [tri, if_neg (by omega), if_pos (by omega)])]
    simp
  have e3 : ∑ x ∈ Finset.range v, g (tri A (A + u) (A + u + x)) = v * g 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => g 2) (fun x _ => by
      rw [tri, if_neg (by omega), if_neg (by omega)])]
    simp
  rw [e1, e2, e3]
  simp

def bt (m : ℕ) (x : ℕ) : Fin 3 := tri (m + 2) (m + 3) x

def dt (m : ℕ) (x : ℕ) : Fin 3 := tri (m + 1) (m + 3) x

def sw (m : ℕ) : Equiv.Perm (Fin (2 * m + 3)) := Equiv.swap ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩

def ty (m : ℕ) (a a' : Fin (2 * m + 3)) : Fin 3 :=
  if a'.val = m + 1 then bt m (sw m a).val else bt m a.val

theorem ty_eq_dt (m : ℕ) (a a' : Fin (2 * m + 3)) (h : a'.val = m + 1 ↔ a.val = m + 1) :
    ty m a a' = dt m a.val := by
  by_cases ha : a.val = m + 1
  · have h1 : a = ⟨m + 1, by omega⟩ := Fin.ext ha
    rw [h1, ty, if_pos (h.mpr ha), sw, Equiv.swap_apply_left]
    simp [bt, dt, tri]
  · rw [ty, if_neg (fun h' => ha (h.mp h'))]
    simp only [bt, dt, tri]
    split_ifs <;> first | rfl | omega

theorem col_count (m : ℕ) (a' : Fin (2 * m + 3)) (g : Fin 3 → ℕ) :
    ∑ a, g (ty m a a') = (m + 2) * g 0 + (m + 3 - (m + 2)) * g 1 + (2 * m + 3 - (m + 3)) * g 2 := by
  by_cases h : a'.val = m + 1
  · rw [Finset.sum_congr rfl (g := fun a => g (bt m (sw m a).val)) (fun a _ => by rw [ty, if_pos h])]
    rw [Equiv.sum_comp (sw m) (fun a => g (bt m a.val))]
    exact count3 _ _ _ (by omega) (by omega) g
  · rw [Finset.sum_congr rfl (g := fun a => g (bt m a.val)) (fun a _ => by rw [ty, if_neg h])]
    exact count3 _ _ _ (by omega) (by omega) g

theorem dg_count (m : ℕ) (g : Fin 3 → ℕ) :
    ∑ a : Fin (2 * m + 3), g (dt m a.val)
      = (m + 1) * g 0 + (m + 3 - (m + 1)) * g 1 + (2 * m + 3 - (m + 3)) * g 2 :=
  count3 _ _ _ (by omega) (by omega) g

noncomputable def luxE (m : ℕ) (eO : Fin (2 * m + 3) × Fin (2 * m + 3) ≃ Fin ((2 * m + 3) * (2 * m + 3))) :
    Fin ((2 * m + 3) * 2) × Fin ((2 * m + 3) * 2) ≃ Fin ((2 * m + 3) * 2 * ((2 * m + 3) * 2)) :=
  (((finProdFinEquiv.prodCongr finProdFinEquiv).symm.trans (Equiv.prodProdProdComm _ _ _ _)).trans
    ((Equiv.prodShear eO (fun p => Pe (ty m p.1 p.2))).trans finProdFinEquiv)).trans
    (finCongr (by ring))

theorem luxE_val (m : ℕ) (eO : Fin (2 * m + 3) × Fin (2 * m + 3) ≃ Fin ((2 * m + 3) * (2 * m + 3)))
    (a a' : Fin (2 * m + 3)) (b b' : Fin 2) :
    (luxE m eO (finProdFinEquiv (a, b), finProdFinEquiv (a', b'))).val
      = (Pm (ty m a a') b b').val + 4 * (eO (a, a')).val := by
  simp [luxE, Pe, Equiv.prodShear_apply]

theorem phi_rev (m : ℕ) (a : Fin (2 * m + 3)) (b : Fin 2) :
    (finProdFinEquiv (a, b) : Fin ((2 * m + 3) * 2)).rev = finProdFinEquiv (a.rev, b.rev) := by
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  simp only [Fin.val_rev, finProdFinEquiv_apply_val]
  omega

theorem magic_lux (m : ℕ) (hO : Magic (2 * m + 3)) : Magic ((2 * m + 3) * 2) := by
  obtain ⟨eO, SO, hr, hc, hd, ha⟩ := hO
  simp only at hr hc hd ha
  refine ⟨luxE m eO, 3 * (2 * m + 3) + 8 * SO, fun i => ?_, fun j => ?_, ?_, ?_⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin (2 * m + 3) × Fin 2 ≃ _).surjective i
    simp only
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [luxE_val, Fin.sum_univ_two]
    rw [Finset.sum_congr rfl (g := fun a' => 3 + 8 * (eO (a, a')).val) (fun a' _ => by
      have := Pm_row (ty m a a') b; omega)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr a]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · obtain ⟨⟨a', b'⟩, rfl⟩ := (finProdFinEquiv : Fin (2 * m + 3) × Fin 2 ≃ _).surjective j
    simp only
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [luxE_val, Fin.sum_univ_two]
    rw [Finset.sum_congr rfl (g := fun a => ((Pm (ty m a a') 0 b').val + (Pm (ty m a a') 1 b').val)
      + 8 * (eO (a, a')).val) (fun a _ => by ring)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc a',
      col_count m a' (fun t => (Pm t 0 b').val + (Pm t 1 b').val)]
    have hv : ∀ b' : Fin 2,
        ((Pm 0 0 b').val + (Pm 0 1 b').val = 4 ∧ (Pm 1 0 b').val + (Pm 1 1 b').val = 1 ∧
          (Pm 2 0 b').val + (Pm 2 1 b').val = 2) ∨
        ((Pm 0 0 b').val + (Pm 0 1 b').val = 2 ∧ (Pm 1 0 b').val + (Pm 1 1 b').val = 5 ∧
          (Pm 2 0 b').val + (Pm 2 1 b').val = 4) := by decide
    rcases hv b' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> omega
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [luxE_val, Fin.sum_univ_two]
    rw [Finset.sum_congr rfl (g := fun a => ((Pm (dt m a.val) 0 0).val + (Pm (dt m a.val) 1 1).val)
      + 8 * (eO (a, a)).val) (fun a _ => by rw [ty_eq_dt m a a Iff.rfl]; ring)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd,
      dg_count m (fun t => (Pm t 0 0).val + (Pm t 1 1).val)]
    have h1 : (Pm 0 0 0).val + (Pm 0 1 1).val = 5 := by decide
    have h2 : (Pm 1 0 0).val + (Pm 1 1 1).val = 2 := by decide
    have h3 : (Pm 2 0 0).val + (Pm 2 1 1).val = 1 := by decide
    rw [h1, h2, h3]
    omega
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [phi_rev, luxE_val, Fin.sum_univ_two]
    have r0 : (0 : Fin 2).rev = 1 := rfl
    have r1 : (1 : Fin 2).rev = 0 := rfl
    rw [r0, r1]
    rw [Finset.sum_congr rfl (g := fun a => ((Pm (dt m a.val) 0 1).val + (Pm (dt m a.val) 1 0).val)
      + 8 * (eO (a, a.rev)).val) (fun a _ => by
        rw [ty_eq_dt m a a.rev (by have := a.isLt; rw [Fin.val_rev]; omega)]; ring)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha,
      dg_count m (fun t => (Pm t 0 1).val + (Pm t 1 0).val)]
    have h1 : (Pm 0 0 1).val + (Pm 0 1 0).val = 1 := by decide
    have h2 : (Pm 1 0 1).val + (Pm 1 1 0).val = 4 := by decide
    have h3 : (Pm 2 0 1).val + (Pm 2 1 0).val = 5 := by decide
    rw [h1, h2, h3]
    omega

theorem magic_all (n : ℕ) (hn : 3 ≤ n) : Magic n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨h, hh⟩
  · rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : n = 4 * m := by omega
      subst this
      exact magic_de m (by omega)
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have : n = (2 * m' + 3) * 2 := by omega
      subst this
      apply magic_lux
      have := magic_odd (m' + 1) (by omega)
      rwa [show 2 * (m' + 1) + 1 = 2 * m' + 3 by ring] at this
  · subst hh
    exact magic_odd h (by omega)

end OMA.A269905

open OMA.A269905 OMA.S_oeis_a269905 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269905.main := by
  classical
  intro hD n hn
  obtain ⟨e, S, hS⟩ := magic_all n hn
  obtain ⟨x, d, hd, hp⟩ := primes_ap hD (n * n)
  have hs : ∃ s, ∃ x, Attainable n s x := ⟨n * x + S * d, x, d, hd, hp, e, affine e S x d hS⟩
  have hn0 : n ≠ 0 := by omega
  rw [a, if_neg hn0, dif_pos hs]
  have key : ∀ s y, Attainable n s y → 0 < y := by
    rintro s y ⟨d', -, hp', -⟩
    have := hp' ⟨0, by positivity⟩
    simpa using this.pos
  exact key _ _ (Nat.find_spec (Nat.find_spec hs))
