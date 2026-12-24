import OMAStatements.S_mo_366383

namespace OMA.S_mo_366383

lemma finRotate_val {q : ℕ} (i : Fin q) : (finRotate q i).val = (i.val + 1) % q := by
  cases q with
  | zero => exact i.elim0
  | succ q =>
    rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have : i.val ≠ q := fun h' => h (Fin.ext h')
      have := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

lemma finRotate_pow_val {q : ℕ} (k : ℕ) (i : Fin q) :
    (((finRotate q) ^ k) i).val = (i.val + k) % q := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- The "Good" (non-crossing, at most two occurrences) property of a sequence. -/
def Good {V : Type*} (X : ℕ → V) (m : ℕ) : Prop :=
  ∀ u v w z, u < v → v ≤ w → w < z → z < m → X u = X w → X v = X z → False

section tour
variable {n : ℕ} {G : Digraph (Fin n)} {q : ℕ}

/-- tail sequence of a tour -/
def TX (t : Fin q ≃ Arc G) (hq : 0 < q) (k : ℕ) : Fin n := (t ⟨k % q, Nat.mod_lt _ hq⟩).1.1

lemma TX_mod (t : Fin q ≃ Arc G) (hq : 0 < q) (k : ℕ) : TX t hq (k % q) = TX t hq k := by
  simp [TX]

lemma TX_add (t : Fin q ≃ Arc G) (hq : 0 < q) (k : ℕ) : TX t hq (k + q) = TX t hq k := by
  simp [TX]

lemma tour_head (t : Fin q ≃ Arc G) (ht : IsEulerianTour G t) (hq : 0 < q) (k : ℕ) :
    (t ⟨k % q, Nat.mod_lt _ hq⟩).1.2 = TX t hq (k + 1) := by
  rw [ht]; unfold TX; congr 3
  apply Fin.ext; rw [finRotate_val]; simp [Nat.add_mod]

end tour


section tour2
variable {n : ℕ} {G : Digraph (Fin n)} {q : ℕ}

lemma tour_head' (t : Fin q ≃ Arc G) (ht : IsEulerianTour G t) (hq : 0 < q) (j : Fin q) :
    (t j).1.2 = TX t hq (j.val + 1) := by
  have := tour_head t ht hq j.val
  rwa [show (⟨j.val % q, Nat.mod_lt _ hq⟩ : Fin q) = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at this

lemma tour_tail' (t : Fin q ≃ Arc G) (hq : 0 < q) (j : Fin q) :
    (t j).1.1 = TX t hq j.val := by
  unfold TX; congr; exact (Fin.ext (Nat.mod_eq_of_lt j.isLt)).symm

def piN (u v w z i : ℕ) : ℕ :=
  if i < u then i else if i < u + (z - w) then w + (i - u)
  else if i < u + (z - w) + (w - v) then v + (i - u - (z - w))
  else if i < z then u + (i - u - (z - w) - (w - v)) else i

lemma piN_lt {u v w z i q : ℕ} (h1 : u < v) (h2 : v ≤ w) (h3 : w < z) (h4 : z < q) (hi : i < q) :
    piN u v w z i < q := by
  unfold piN; split_ifs <;> omega

lemma piN_inj {u v w z i j q : ℕ} (h1 : u < v) (h2 : v ≤ w) (h3 : w < z) (h4 : z < q)
    (hi : i < q) (hj : j < q) (h : piN u v w z i = piN u v w z j) : i = j := by
  unfold piN at h; split_ifs at h <;> omega

lemma piN_step {u v w z q i : ℕ} (h1 : u < v) (h2 : v ≤ w) (h3 : w < z) (h4 : z < q) (hi : i < q) :
    (piN u v w z i + 1 = piN u v w z ((i + 1) % q) ∨
      (piN u v w z i + 1 = u ∧ piN u v w z ((i + 1) % q) = w) ∨
      (piN u v w z i + 1 = w ∧ piN u v w z ((i + 1) % q) = u) ∨
      (piN u v w z i + 1 = v ∧ piN u v w z ((i + 1) % q) = z) ∨
      (piN u v w z i + 1 = z ∧ piN u v w z ((i + 1) % q) = v) ∨
      (v = w ∧ (piN u v w z i + 1 = z ∧ piN u v w z ((i + 1) % q) = u ∨
        piN u v w z i + 1 = u ∧ piN u v w z ((i + 1) % q) = z)) ∨
      (piN u v w z i + 1 = q ∧ piN u v w z ((i + 1) % q) = 0) ∨
      (u = 0 ∧ piN u v w z i + 1 = q ∧ piN u v w z ((i + 1) % q) = w)) := by
  have hm : (i + 1) % q = if i + 1 < q then i + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show i + 1 = q by omega, Nat.mod_self]
  rw [hm]
  unfold piN
  split_ifs <;>
  first
  | exact Or.inl (by omega)
  | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))))

theorem good_of_unique (t : Fin q ≃ Arc G) (ht : IsEulerianTour G t) (hq : 0 < q)
    (huniq : ∀ t' : Fin q ≃ Arc G, IsEulerianTour G t' → ∃ k : ℕ, ∀ i, t' i = t ((finRotate q ^ k) i)) :
    Good (TX t hq) q := by
  intro u v w z h1 h2 h3 h4 huw hvz
  set X := TX t hq with hX
  have hper : X q = X 0 := by
    have := TX_add t hq 0; simpa using this
  have key : ∀ a b, (a = b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u) ∨ (a = v ∧ b = z) ∨ (a = z ∧ b = v)
      ∨ (v = w ∧ (a = z ∧ b = u ∨ a = u ∧ b = z)) ∨ (a = q ∧ b = 0) ∨ (u = 0 ∧ a = q ∧ b = w))
      → X a = X b := by
    intro a b h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hvw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · rw [h]
    · exact huw
    · exact huw.symm
    · exact hvz
    · exact hvz.symm
    · rw [← hvz, hvw, ← huw]
    · rw [huw, ← hvw, hvz]
    · exact hper
    · rw [hper, ← huw, hu]
  let π : Fin q → Fin q := fun i => ⟨piN u v w z i.val, piN_lt h1 h2 h3 h4 i.isLt⟩
  have hπ : Function.Injective π := by
    intro i j h
    exact Fin.ext (piN_inj h1 h2 h3 h4 i.isLt j.isLt (congrArg Fin.val h))
  have hπb : Function.Bijective π := Finite.injective_iff_bijective.mp hπ
  let t' : Fin q ≃ Arc G := (Equiv.ofBijective π hπb).trans t
  have ht' : IsEulerianTour G t' := by
    intro i
    simp only [t', Equiv.trans_apply, Equiv.ofBijective_apply]
    rw [tour_head' t ht hq, tour_tail' t hq]
    simp only [π, finRotate_val]
    exact key _ _ (piN_step h1 h2 h3 h4 i.isLt)
  obtain ⟨k, hk⟩ := huniq t' ht'
  have e1 := hk ⟨z - 1, by omega⟩
  have e2 := hk ⟨z, h4⟩
  simp only [t', Equiv.trans_apply, Equiv.ofBijective_apply] at e1 e2
  have f1 := congrArg Fin.val (t.injective e1)
  have f2 := congrArg Fin.val (t.injective e2)
  simp only [π, finRotate_pow_val] at f1 f2
  have g1 : piN u v w z (z - 1) = v - 1 := by unfold piN; split_ifs <;> omega
  have g2 : piN u v w z z = z := by unfold piN; split_ifs <;> omega
  rw [g1] at f1; rw [g2] at f2
  have : (z + k) % q = ((z - 1 + k) % q + 1 % q) % q := by
    rw [← Nat.add_mod]; congr 1; omega
  rw [← f1, Nat.mod_eq_of_lt (show 1 < q by omega), show v - 1 + 1 = v by omega,
    Nat.mod_eq_of_lt (show v < q by omega), ← f2] at this
  omega

end tour2

lemma good_three {V : Type*} {X : ℕ → V} {m : ℕ} (hg : Good X m) {a b c : ℕ}
    (ha : a < m) (hb : b < m) (hc : c < m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e1 : X a = X b) (e2 : X a = X c) : False := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  · exact hg a b b c h1 le_rfl h3 hc e1 (e1.symm.trans e2)
  · exact hg a c c b h2 le_rfl h3 hb e2 (e2.symm.trans e1)
  · omega
  · exact hg c a a b h2 le_rfl h1 hb e2.symm e1
  · exact hg b a a c h1 le_rfl h2 hc e1.symm e2
  · omega
  · exact hg b c c a h3 le_rfl h2 ha (e1.symm.trans e2) e2.symm
  · exact hg c b b a h3 le_rfl h1 ha (e2.symm.trans e1) e1.symm

lemma good_nci {V : Type*} {X : ℕ → V} {m : ℕ} (hg : Good X m) {P1 P2 r r' : ℕ}
    (h12 : P1 < P2) (h2m : P2 < m) (hr'm : r' < m) (hP : X P1 = X P2) (hr : X r = X r')
    (hr1 : P1 < r) (hr2 : r < P2) (hn : ¬ (P1 < r' ∧ r' < P2)) (hne1 : r' ≠ P1) (hne2 : r' ≠ P2) :
    False := by
  rcases Nat.lt_or_gt_of_ne hne1 with h | h
  · exact hg r' P1 r P2 h hr1.le hr2 h2m hr.symm hP
  · have : P2 < r' := by omega
    exact hg P1 r P2 r' hr1 hr2.le this hr'm hP hr

section tour3
variable {n : ℕ} {G : Digraph (Fin n)} {q : ℕ}

def cyc (p j r : ℕ) : Prop := if p ≤ j then p ≤ r ∧ r < j else (p ≤ r ∨ r < j)

theorem succ_eq (t t' : Fin q ≃ Arc G) (ht : IsEulerianTour G t) (ht' : IsEulerianTour G t')
    (hq : 0 < q) (hg : Good (TX t hq) q) (m : Fin q) :
    t' (finRotate q m) = t (finRotate q (t.symm (t' m))) := by
  set X := TX t hq with hX
  set i := (t.symm (t' m)).val with hi_def
  have hiq : i < q := (t.symm (t' m)).isLt
  set p := (i + 1) % q with hp_def
  have hpq : p < q := Nat.mod_lt _ hq
  have hp_cases : (i + 1 < q ∧ p = i + 1) ∨ (i + 1 = q ∧ p = 0) := by
    rcases Nat.lt_or_ge (i + 1) q with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · right; refine ⟨by omega, ?_⟩; rw [hp_def, show i + 1 = q by omega, Nat.mod_self]
  -- index of the arc t' (rot m)
  set j := (t.symm (t' (finRotate q m))).val with hj_def
  have hjq : j < q := (t.symm (t' (finRotate q m))).isLt
  -- general facts
  have tailX : ∀ r : Fin q, (t r).1.1 = X r.val := fun r => tour_tail' t hq r
  have headX : ∀ r : Fin q, (t r).1.2 = X (r.val + 1) := fun r => tour_head' t ht hq r
  have Xmod : ∀ k, X (k % q) = X k := fun k => TX_mod t hq k
  -- successor in t' : tail of t'(rot s) = head of t' s
  have step : ∀ s : Fin q, X (t.symm (t' (finRotate q s))).val = X ((t.symm (t' s)).val + 1) := by
    intro s
    rw [← tailX, ← headX]; simp only [Equiv.apply_symm_apply]; exact (ht' s).symm
  have hXj : X j = X p := by rw [hj_def, step m, ← hi_def, hp_def, Xmod]
  suffices hjp : j = p by
    have : t.symm (t' (finRotate q m)) = finRotate q (t.symm (t' m)) := by
      apply Fin.ext; rw [finRotate_val]; exact hjp
    rw [← this, Equiv.apply_symm_apply]
  by_contra hjp
  -- closure
  have closure : ∀ s : Fin q, cyc p j (t.symm (t' s)).val → cyc p j (t.symm (t' (finRotate q s))).val := by
    intro s hs
    set r := (t.symm (t' s)).val with hr_def
    have hrq : r < q := (t.symm (t' s)).isLt
    set r' := (t.symm (t' (finRotate q s))).val with hr'_def
    have hr'q : r' < q := (t.symm (t' (finRotate q s))).isLt
    have hXr' : X r' = X ((r + 1) % q) := by rw [hr'_def, step s, Xmod]
    have hr1q : (r + 1) % q < q := Nat.mod_lt _ hq
    have hr1_cases : (r + 1 < q ∧ (r + 1) % q = r + 1) ∨ (r + 1 = q ∧ (r + 1) % q = 0) := by
      rcases Nat.lt_or_ge (r + 1) q with h | h
      · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
      · right; refine ⟨by omega, ?_⟩; rw [show r + 1 = q by omega, Nat.mod_self]
    have hri : r ≠ i := by
      intro h; unfold cyc at hs; split_ifs at hs <;> omega
    have hr1p : (r + 1) % q ≠ p := by
      intro h
      apply hri
      rcases hr1_cases with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hp_cases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    by_cases hr1j : (r + 1) % q = j
    · -- arrives at a
      have hr'X : X r' = X j := by rw [hXr', hr1j]
      have hr'p : r' = p := by
        by_contra hne
        by_cases hr'j : r' = j
        · -- then t' (rot s) = t' (rot m)
          have : t.symm (t' (finRotate q s)) = t.symm (t' (finRotate q m)) := Fin.ext hr'j
          have hsm : s = m := by
            have := (finRotate q).injective (t'.injective (t.symm.injective this)); exact this
          apply hri; rw [hr_def, hi_def, hsm]
        · exact good_three hg hpq hjq hr'q (Ne.symm hjp) (Ne.symm hne) (Ne.symm hr'j) hXj.symm
            (hXj.symm.trans hr'X.symm)
      rw [hr'p]; unfold cyc; split_ifs <;> omega
    · have hc1 : cyc p j ((r + 1) % q) := by
        unfold cyc at hs ⊢; split_ifs at hs ⊢ <;> omega
      have hab : X ((r + 1) % q) ≠ X p := by
        intro h
        exact good_three hg hpq hjq hr1q (Ne.symm hjp) (Ne.symm hr1p) (Ne.symm hr1j) hXj.symm h.symm
      have hr'p : r' ≠ p := by intro h; apply hab; rw [← hXr', h]
      have hr'j : r' ≠ j := by intro h; apply hab; rw [← hXr', h, hXj]
      unfold cyc at hc1 ⊢
      split_ifs at hc1 ⊢ with hpj
      · by_contra hn
        exact good_nci hg (show p < j by omega) hjq hr'q hXj.symm hXr'.symm (hc1.1.lt_of_ne' hr1p) hc1.2
          (fun hh => hn ⟨hh.1.le, hh.2⟩) hr'p hr'j |>.elim
      · by_contra hn
        have hjp' : j < p := by omega
        -- (r+1)%q is outside [j,p]; so r' outside too
        have hin : ¬ (j < (r + 1) % q ∧ (r + 1) % q < p) := by omega
        have hin' : j < r' ∧ r' < p := by
          constructor <;> by_contra hh <;> apply hn <;> omega
        exact good_nci hg hjp' hpq hr1q hXj hXr' hin'.1 hin'.2 hin hr1j hr1p
  -- p is in I
  have hpI : cyc p j p := by unfold cyc; split_ifs <;> omega
  set s0 := t'.symm (t ⟨p, hpq⟩) with hs0
  have hs0I : cyc p j (t.symm (t' s0)).val := by simp [hs0, hpI]
  have iter : ∀ c : ℕ, cyc p j (t.symm (t' ((finRotate q ^ c) s0))).val := by
    intro c
    induction c with
    | zero => simpa using hs0I
    | succ c ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; exact closure _ ih
  have hc := iter (m.val + 1 + q - s0.val)
  have : (finRotate q ^ (m.val + 1 + q - s0.val)) s0 = finRotate q m := by
    apply Fin.ext; rw [finRotate_pow_val, finRotate_val]
    have := s0.isLt
    rw [show s0.val + (m.val + 1 + q - s0.val) = (m.val + 1) + q by omega, Nat.add_mod_right]
  rw [this, ← hj_def] at hc
  unfold cyc at hc; split_ifs at hc <;> omega

theorem rot_of_succ (t t' : Fin q ≃ Arc G)
    (hs : ∀ m, t' (finRotate q m) = t (finRotate q (t.symm (t' m)))) :
    ∃ k : ℕ, ∀ i, t' i = t ((finRotate q ^ k) i) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; exact ⟨0, fun i => i.elim0⟩
  refine ⟨(t.symm (t' ⟨0, hq⟩)).val, ?_⟩
  have : ∀ a (ha : a < q), t' ⟨a, ha⟩ = t ⟨(a + (t.symm (t' ⟨0, hq⟩)).val) % q, Nat.mod_lt _ hq⟩ := by
    intro a
    induction a with
    | zero => intro ha; simp [Nat.mod_eq_of_lt (t.symm (t' ⟨0, hq⟩)).isLt]
    | succ a ih =>
      intro ha
      have e : (⟨a + 1, ha⟩ : Fin q) = finRotate q ⟨a, by omega⟩ := by
        apply Fin.ext; rw [finRotate_val, Nat.mod_eq_of_lt ha]
      rw [e, hs, ih (by omega), Equiv.symm_apply_apply]
      congr 1; apply Fin.ext; rw [finRotate_val]
      simp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  intro i
  rw [this i.val i.isLt]; congr 1; apply Fin.ext; rw [finRotate_pow_val]

end tour3

section words
variable {n : ℕ}

def WP (W : ℕ → Fin n) (m : ℕ) : Prop :=
  0 < m ∧ (∀ i, W (i + m) = W i) ∧ Good W m ∧ ∀ a, ∃ i j, i < j ∧ j < m ∧ W i = a ∧ W j = a

def GW (W : ℕ → Fin n) (m : ℕ) : Digraph (Fin n) :=
  ⟨fun a b => a ≠ b ∧ ∃ i < m, W i = a ∧ W (i + 1) = b⟩

lemma per_mul {W : ℕ → Fin n} {m : ℕ} (hW : ∀ i, W (i + m) = W i) (i c : ℕ) :
    W (i + m * c) = W i := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, ← add_assoc, hW, ih]

lemma per_mod {W : ℕ → Fin n} {m : ℕ} (hW : ∀ i, W (i + m) = W i) (i : ℕ) :
    W (i % m) = W i := by
  conv_rhs => rw [← Nat.mod_add_div i m]
  rw [per_mul hW]

lemma per_mod_succ {W : ℕ → Fin n} {m : ℕ} (hW : ∀ i, W (i + m) = W i) (i : ℕ) :
    W (i % m + 1) = W (i + 1) := by
  conv_rhs => rw [← Nat.mod_add_div i m]
  rw [add_right_comm, per_mul hW]

lemma const_run (W : ℕ → Fin n) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → W i = W (i + 1)) : W a = W b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [ih (by omega) (fun i h1 h2 => h i h1 (by omega)), h b (by omega) (by omega)]
    · rw [show a = b + 1 by omega]

lemma ivt (W : ℕ → Fin n) (a : Fin n) (s e : ℕ) (hse : s ≤ e) (hs : W s = a) (he : W e ≠ a) :
    ∃ i, s ≤ i ∧ i < e ∧ W i = a ∧ W (i + 1) ≠ a := by
  by_contra hcon
  push Not at hcon
  apply he
  have : ∀ k, s + k ≤ e → W (s + k) = a := by
    intro k
    induction k with
    | zero => intro; simpa using hs
    | succ k ih =>
      intro hk
      rw [← add_assoc]; exact hcon _ (by omega) (by omega) (ih (by omega))
  have := this (e - s) (by omega)
  rwa [show s + (e - s) = e by omega] at this

lemma trans_inj {W : ℕ → Fin n} {m : ℕ} (hwp : WP W m) {i j : ℕ} (hi : i < m) (hj : j < m)
    (hne : W i ≠ W (i + 1)) (h1 : W i = W j) (h2 : W (i + 1) = W (j + 1)) : i = j := by
  obtain ⟨hm, hW, hg, -⟩ := hwp
  have key : ∀ i j, i < j → j < m → W i ≠ W (i + 1) → W i = W j → W (i + 1) = W (j + 1) → False := by
    intro i j hij hj hne h1 h2
    rcases Nat.lt_or_ge (j + 1) m with hj1 | hj1
    · exact hg i (i + 1) j (j + 1) (by omega) (by omega) (by omega) hj1 h1 h2
    · have hjm : j + 1 = m := by omega
      have hW0 : W (j + 1) = W 0 := by rw [hjm]; simpa using hW 0
      have hi0 : i ≠ 0 := by
        rintro rfl; exact hne (h2.trans hW0).symm
      have hij1 : i + 1 ≠ j := by
        intro h; apply hne; rw [h1, h]
      exact hg 0 i (i + 1) j (by omega) (by omega) (by omega) hj (h2.trans hW0).symm h1
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj hne h1 h2).elim
  · exact h
  · exact (key j i h hi (by rwa [← h1, ← h2]) h1.symm h2.symm).elim

lemma other_letter (hn : 2 ≤ n) (a : Fin n) : ∃ b : Fin n, b ≠ a := by
  by_cases h : a.val = 0
  · exact ⟨⟨1, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩

lemma exists_out {W : ℕ → Fin n} {m : ℕ} (hn : 2 ≤ n) (hwp : WP W m) (a : Fin n) :
    ∃ i < m, W i = a ∧ W (i + 1) ≠ a := by
  obtain ⟨hm, hW, hg, hall⟩ := hwp
  obtain ⟨i0, j0, hij0, hj0, hi0a, -⟩ := hall a
  obtain ⟨b, hb⟩ := other_letter hn a
  obtain ⟨r, r2, hrr2, hr2, hrb, -⟩ := hall b
  obtain ⟨i, -, -, hia, hi1⟩ := ivt W a i0 (r + m) (by omega) hi0a (by rw [hW, hrb]; exact hb)
  exact ⟨i % m, Nat.mod_lt _ hm, by rw [per_mod hW, hia], by rw [per_mod_succ hW]; exact hi1⟩

end words

end OMA.S_mo_366383


namespace OMA.S_mo_366383

section ncl
open List
variable {α : Type*} [DecidableEq α]

/-- non-crossing list with every letter at most twice -/
def NCL (l : List α) : Prop := (∀ a b : α, ¬ [a, b, a, b] <+ l) ∧ ∀ a, l.count a ≤ 2

lemma two_le_count_of_sublist {l : List α} {a : α} (h : [a, a] <+ l) : 2 ≤ l.count a := by
  have := h.count_le a; simpa using this

lemma three_le_count_of_sublist {l : List α} {a : α} (h : [a, a, a] <+ l) : 3 ≤ l.count a := by
  have := h.count_le a; simpa using this

lemma NCL.sublist {l l' : List α} (h : NCL l') (hs : l <+ l') : NCL l :=
  ⟨fun a b hab => h.1 a b (hab.trans hs), fun a => (hs.count_le a).trans (h.2 a)⟩

omit [DecidableEq α] in
lemma sublist_of_idx4 (l : List α) (i j k m : ℕ) (hij : i < j) (hjk : j < k) (hkm : k < m)
    (hm : m < l.length) :
    [l[i], l[j], l[k], l[m]] <+ l := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let f : Fin 4 → Fin l.length := ![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, ⟨m, hm⟩]
  have hf : StrictMono f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [f, Fin.lt_def] <;> omega
  refine ⟨OrderEmbedding.ofStrictMono f hf, ?_⟩
  intro ix
  fin_cases ix <;> rfl

omit [DecidableEq α] in
lemma sublist_of_idx3 (l : List α) (i j k : ℕ) (hij : i < j) (hjk : j < k)
    (hm : k < l.length) :
    [l[i], l[j], l[k]] <+ l := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let f : Fin 3 → Fin l.length := ![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hm⟩]
  have hf : StrictMono f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [f, Fin.lt_def] <;> omega
  refine ⟨OrderEmbedding.ofStrictMono f hf, ?_⟩
  intro ix
  fin_cases ix <;> rfl

omit [DecidableEq α] in
lemma sublist_of_idx2 (l : List α) (i j : ℕ) (hij : i < j) (hm : j < l.length) :
    [l[i], l[j]] <+ l := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let f : Fin 2 → Fin l.length := ![⟨i, by omega⟩, ⟨j, hm⟩]
  have hf : StrictMono f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [f, Fin.lt_def]
  refine ⟨OrderEmbedding.ofStrictMono f hf, ?_⟩
  intro ix
  fin_cases ix <;> rfl

/-- periodic extension -/
def ext (l : List α) (h : 0 < l.length) (i : ℕ) : α := l[i % l.length]'(Nat.mod_lt _ h)

lemma good_of_NCL {l : List α} (h : 0 < l.length) (hl : NCL l) : Good (ext l h) l.length := by
  intro u v w z h1 h2 h3 h4 e1 e2
  simp only [ext, Nat.mod_eq_of_lt (show u < l.length by omega), Nat.mod_eq_of_lt (show v < l.length by omega),
    Nat.mod_eq_of_lt (show w < l.length by omega), Nat.mod_eq_of_lt h4] at e1 e2
  rcases Nat.lt_or_eq_of_le h2 with h2 | h2
  · have := sublist_of_idx4 l u v w z h1 h2 h3 h4
    rw [← e1, ← e2] at this
    exact hl.1 _ _ this
  · subst h2
    have := sublist_of_idx3 l u v z h1 h3 h4
    rw [← e1, ← e2, e1] at this
    have := three_le_count_of_sublist this
    have := hl.2 l[v]; omega

lemma NCL_of_good {l : List α} (h : 0 < l.length) (hg : Good (ext l h) l.length) : NCL l := by
  constructor
  · intro a b hs
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq] at hs
    obtain ⟨f, hf⟩ := hs
    let i0 : Fin [a, b, a, b].length := ⟨0, by simp⟩
    let i1 : Fin [a, b, a, b].length := ⟨1, by simp⟩
    let i2 : Fin [a, b, a, b].length := ⟨2, by simp⟩
    let i3 : Fin [a, b, a, b].length := ⟨3, by simp⟩
    have m01 : (f i0).val < (f i1).val := f.strictMono (by simp [i0, i1, Fin.lt_def])
    have m12 : (f i1).val < (f i2).val := f.strictMono (by simp [i2, i1, Fin.lt_def])
    have m23 : (f i2).val < (f i3).val := f.strictMono (by simp [i2, i3, Fin.lt_def])
    have g0 := hf i0; have g1 := hf i1; have g2 := hf i2; have g3 := hf i3
    simp [i0, i1, i2, i3] at g0 g1 g2 g3
    apply hg (f i0) (f i1) (f i2) (f i3) m01 m12.le m23 (f i3).isLt
    · simp only [ext, Nat.mod_eq_of_lt (f i0).isLt, Nat.mod_eq_of_lt (f i2).isLt]; exact g0.symm.trans g2
    · simp only [ext, Nat.mod_eq_of_lt (f i1).isLt, Nat.mod_eq_of_lt (f i3).isLt]; exact g1.symm.trans g3
  · intro a
    by_contra hc
    have hs : [a, a, a] <+ l := List.replicate_sublist_iff.mpr (show 3 ≤ l.count a by omega)
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq] at hs
    obtain ⟨f, hf⟩ := hs
    let i0 : Fin [a, a, a].length := ⟨0, by simp⟩
    let i1 : Fin [a, a, a].length := ⟨1, by simp⟩
    let i2 : Fin [a, a, a].length := ⟨2, by simp⟩
    have m01 : (f i0).val < (f i1).val := f.strictMono (by simp [i0, i1, Fin.lt_def])
    have m12 : (f i1).val < (f i2).val := f.strictMono (by simp [i2, i1, Fin.lt_def])
    have g0 := hf i0; have g1 := hf i1; have g2 := hf i2
    simp [i0, i1, i2] at g0 g1 g2
    apply hg (f i0) (f i1) (f i1) (f i2) m01 le_rfl m12 (f i2).isLt
    · simp only [ext, Nat.mod_eq_of_lt (f i0).isLt, Nat.mod_eq_of_lt (f i1).isLt]; exact g0.symm.trans g1
    · simp only [ext, Nat.mod_eq_of_lt (f i1).isLt, Nat.mod_eq_of_lt (f i2).isLt]; exact g1.symm.trans g2

end ncl

end OMA.S_mo_366383

namespace OMA.S_mo_366383

section expand
open List
variable {α : Type*} [DecidableEq α]

def rep (m : α → ℕ) (X : List α) : List α := X.flatMap (fun b => replicate (m b) b)

omit [DecidableEq α] in
lemma rep_nil (m : α → ℕ) : rep m [] = [] := by simp [rep]

omit [DecidableEq α] in
lemma rep_cons (m : α → ℕ) (a : α) (X : List α) :
    rep m (a :: X) = replicate (m a) a ++ rep m X := by simp [rep]

omit [DecidableEq α] in
lemma rep_append (m : α → ℕ) (X Y : List α) : rep m (X ++ Y) = rep m X ++ rep m Y := by
  simp [rep]

lemma count_rep (m : α → ℕ) (X : List α) (a : α) : (rep m X).count a = X.count a * m a := by
  induction X with
  | nil => simp [rep]
  | cons b X ih =>
    rw [rep_cons, count_append, ih, count_cons]
    by_cases h : b = a
    · subst h; simp [count_replicate]; ring
    · simp [count_replicate, h]

omit [DecidableEq α] in
lemma sublist_rep (m : α → ℕ) (hm : ∀ b, 1 ≤ m b) (X : List α) : X <+ rep m X := by
  induction X with
  | nil => simp [rep]
  | cons a X ih =>
    rw [rep_cons]
    obtain ⟨k, hk⟩ : ∃ k, m a = k + 1 := ⟨m a - 1, by have := hm a; omega⟩
    rw [hk, replicate_succ, cons_append]
    exact (ih.trans (sublist_append_right _ _)).cons_cons a

omit [DecidableEq α] in
lemma chain_sublist_rep (m : α → ℕ) (X : List α) :
    ∀ l : List α, IsChain (· ≠ ·) l → l <+ rep m X → l <+ X := by
  induction X with
  | nil => intro l _ h; rw [rep_nil] at h; exact h
  | cons a X ih =>
    intro l hl h
    rw [rep_cons, sublist_append_iff] at h
    obtain ⟨r1, r2, rfl, h1, h2⟩ := h
    rw [sublist_replicate_iff] at h1
    obtain ⟨j, -, rfl⟩ := h1
    have hr2 : IsChain (· ≠ ·) r2 := (isChain_append.mp hl).2.1
    have := ih r2 hr2 h2
    match j, hl with
    | 0, _ => simpa using this.trans (sublist_cons_self a X)
    | 1, _ => simpa using this.cons_cons a
    | j + 2, hl =>
      simp [replicate_succ, isChain_cons_cons] at hl

lemma NCL_rep (m : α → ℕ) (X : List α) (hX : NCL X) (hc : ∀ a, (rep m X).count a ≤ 2) :
    NCL (rep m X) := by
  refine ⟨fun a b hs => ?_, hc⟩
  by_cases hab : a = b
  · subst hab
    have := hs.count_le a
    have := hc a
    simp at *; omega
  · have hch : IsChain (· ≠ ·) [a, b, a, b] := by
      simp [isChain_cons_cons, hab, Ne.symm hab]
    exact hX.1 a b (chain_sublist_rep m X _ hch hs)

omit [DecidableEq α] in
lemma head?_rep (m : α → ℕ) (hm : ∀ b, 1 ≤ m b) (X : List α) : (rep m X).head? = X.head? := by
  cases X with
  | nil => simp [rep]
  | cons a X =>
    rw [rep_cons]
    obtain ⟨k, hk⟩ : ∃ k, m a = k + 1 := ⟨m a - 1, by have := hm a; omega⟩
    rw [hk, replicate_succ]; simp

omit [DecidableEq α] in
lemma getLast?_rep (m : α → ℕ) (hm : ∀ b, 1 ≤ m b) (X : List α) :
    (rep m X).getLast? = X.getLast? := by
  induction X using List.reverseRecOn with
  | nil => simp [rep]
  | append_singleton X a _ =>
    rw [rep_append, getLast?_append, getLast?_concat]
    obtain ⟨k, hk⟩ : ∃ k, m a = k + 1 := ⟨m a - 1, by have := hm a; omega⟩
    simp [rep, hk, replicate_succ']

lemma NCL_rotate_one {l : List α} (hl : NCL l) : NCL (l.rotate 1) := by
  cases l with
  | nil => simpa using hl
  | cons c r =>
    rw [rotate_cons_succ, rotate_zero]
    refine ⟨fun a b hs => ?_, fun a => ?_⟩
    · rw [sublist_append_iff] at hs
      obtain ⟨r1, r2, he, h1, h2⟩ := hs
      rw [sublist_singleton] at h2
      rcases h2 with rfl | rfl
      · simp at he; subst he
        exact hl.1 a b (h1.trans (sublist_cons_self c r))
      · have := List.append_inj' (s₁ := [a, b, a]) (t₁ := [b]) (s₂ := r1) (t₂ := [c])
          (by simpa using he) rfl
        obtain ⟨rfl, hbc⟩ := this
        simp at hbc; subst hbc
        exact hl.1 b a (h1.cons_cons b)
    · have := hl.2 a
      rw [(perm_append_singleton c r).count_eq]; simpa using this

lemma NCL_rotate {l : List α} (hl : NCL l) (k : ℕ) : NCL (l.rotate k) := by
  induction k with
  | zero => simpa using hl
  | succ k ih =>
    have := NCL_rotate_one ih
    rwa [rotate_rotate] at this

end expand

end OMA.S_mo_366383

namespace OMA.S_mo_366383

section expand2
open List
variable {α : Type*} [DecidableEq α]

def QS (α : Type*) [DecidableEq α] : Set (List α) :=
  {X | IsChain (· ≠ ·) X ∧ X.head? ≠ X.getLast? ∧ NCL X ∧ ∀ a, a ∈ X}

def Q1S (α : Type*) [DecidableEq α] : Set (List α) :=
  {X | X ∈ QS α ∧ ∀ a ∈ X.head?, X.count a = 1}

def NCW (α : Type*) [DecidableEq α] : Set (List α) :=
  {w | (∀ a, w.count a = 2) ∧ NCL w}

def mult (X : List α) (a : α) : ℕ := if X.count a = 1 then 2 else 1

lemma mult_pos (X : List α) (a : α) : 1 ≤ mult X a := by unfold mult; split_ifs <;> omega

def expd (X : List α) : List α := rep (mult X) X

lemma count_expd (X : List α) (a : α) : (expd X).count a = X.count a * mult X a := count_rep _ _ _

lemma expd_mem {X : List α} (hX : X ∈ QS α) : expd X ∈ NCW α := by
  obtain ⟨-, -, hn, hall⟩ := hX
  have hc : ∀ a, (expd X).count a = 2 := by
    intro a
    rw [count_expd]
    have h1 : 0 < X.count a := count_pos_iff.mpr (hall a)
    have h2 := hn.2 a
    rcases (show X.count a = 1 ∨ X.count a = 2 by omega) with h | h <;> simp [mult, h]
  exact ⟨hc, NCL_rep _ _ hn (fun a => (hc a).le)⟩

lemma NCW_rotate {w : List α} (hw : w ∈ NCW α) (k : ℕ) : w.rotate k ∈ NCW α :=
  ⟨fun a => by rw [(rotate_perm w k).count_eq]; exact hw.1 a, NCL_rotate hw.2 k⟩

omit [DecidableEq α] in
lemma rle (w : List α) : ∃ R : List (α × ℕ), (∀ p ∈ R, 1 ≤ p.2) ∧
    IsChain (· ≠ ·) (R.map Prod.fst) ∧ w = R.flatMap (fun p => replicate p.2 p.1) := by
  classical
  induction w with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons c w ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih
    cases R with
    | nil => exact ⟨[(c, 1)], by simp, by simp, by simp_all⟩
    | cons p R =>
      by_cases hcp : c = p.1
      · refine ⟨(c, p.2 + 1) :: R, ?_, ?_, ?_⟩
        · intro x hx; simp at hx; rcases hx with rfl | hx
          · simp
          · exact h1 x (by simp [hx])
        · simpa [hcp] using h2
        · rw [h3]; simp [replicate_succ, hcp]
      · refine ⟨(c, 1) :: p :: R, ?_, ?_, ?_⟩
        · intro x hx; simp at hx; rcases hx with rfl | rfl | hx
          · simp
          · exact h1 _ (by simp)
          · exact h1 x (by simp [hx])
        · simp only [map_cons] at h2 ⊢
          exact isChain_cons_cons.mpr ⟨hcp, h2⟩
        · rw [h3]; simp

lemma count_flatMap_R (R : List (α × ℕ)) (a : α) :
    (R.flatMap (fun p => replicate p.2 p.1)).count a =
      ((R.filter (fun p => p.1 = a)).map Prod.snd).sum := by
  induction R with
  | nil => simp
  | cons p R ih =>
    rw [flatMap_cons, count_append, ih, filter_cons]
    by_cases h : p.1 = a
    · simp [h, count_replicate]
    · simp [h, count_replicate]

lemma count_map_fst (R : List (α × ℕ)) (a : α) :
    (R.map Prod.fst).count a = (R.filter (fun p => p.1 = a)).length := by
  induction R with
  | nil => simp
  | cons p R ih =>
    rw [map_cons, count_cons, ih, filter_cons]
    by_cases h : p.1 = a <;> simp [h]

omit [DecidableEq α] in
lemma len_le_sum (F : List (α × ℕ)) (hF : ∀ p ∈ F, 1 ≤ p.2) : F.length ≤ (F.map Prod.snd).sum := by
  induction F with
  | nil => simp
  | cons p F ih =>
    simp only [length_cons, map_cons, sum_cons]
    have := hF p (by simp); have := ih (fun q hq => hF q (by simp [hq])); omega

omit [DecidableEq α] in
lemma sum_ge (F : List (α × ℕ)) (hF : ∀ p ∈ F, 1 ≤ p.2) (p : α × ℕ) (hp : p ∈ F) :
    p.2 + (F.length - 1) ≤ (F.map Prod.snd).sum := by
  induction F with
  | nil => simp at hp
  | cons q F ih =>
    simp only [length_cons, map_cons, sum_cons]
    rcases mem_cons.mp hp with rfl | hp
    · have := len_le_sum F (fun q hq => hF q (by simp [hq])); omega
    · have := ih (fun q hq => hF q (by simp [hq])) hp
      have := hF q (by simp)
      omega

omit [DecidableEq α] in
lemma map_fst_sublist (R : List (α × ℕ)) (hR : ∀ p ∈ R, 1 ≤ p.2) :
    R.map Prod.fst <+ R.flatMap (fun p => replicate p.2 p.1) := by
  induction R with
  | nil => simp
  | cons p R ih =>
    rw [map_cons, flatMap_cons]
    obtain ⟨k, hk⟩ : ∃ k, p.2 = k + 1 := ⟨p.2 - 1, by have := hR p (by simp); omega⟩
    rw [hk, replicate_succ, cons_append]
    exact ((ih (fun q hq => hR q (by simp [hq]))).trans (sublist_append_right _ _)).cons_cons _

lemma collapse {w : List α} (hw : w ∈ NCW α) (hne : w.head? ≠ w.getLast?) :
    ∃ X ∈ QS α, expd X = w := by
  obtain ⟨R, h1, h2, h3⟩ := rle w
  set X := R.map Prod.fst with hX
  have hmul : ∀ p ∈ R, p.2 = mult X p.1 := by
    intro p hp
    set F := R.filter (fun q => q.1 = p.1) with hF
    have hpF : p ∈ F := by simp [hF, hp]
    have hFpos : ∀ q ∈ F, 1 ≤ q.2 := fun q hq => h1 q (mem_of_mem_filter hq)
    have hsum : (F.map Prod.snd).sum = 2 := by
      rw [hF, ← count_flatMap_R, ← h3]; exact hw.1 _
    have hlen : X.count p.1 = F.length := by rw [hX, count_map_fst]
    have hle := len_le_sum F hFpos
    have hge := sum_ge F hFpos p hpF
    have hpos : 0 < F.length := length_pos_of_mem hpF
    unfold mult
    rw [hlen]
    split_ifs with hl
    · obtain ⟨q, hq⟩ := length_eq_one_iff.mp hl
      rw [hq] at hpF hsum
      simp at hpF hsum; subst hpF; exact hsum
    · have := h1 p hp; omega
  have hw' : expd X = w := by
    rw [h3, expd, rep, hX, flatMap_map]
    exact flatMap_congr (fun p hp => by rw [hmul p hp])
  refine ⟨X, ⟨h2, ?_, ?_, ?_⟩, hw'⟩
  · rw [← head?_rep (mult X) (mult_pos X) X, ← getLast?_rep (mult X) (mult_pos X) X]
    have e := hw'; unfold expd at e; rw [e]; exact hne
  · refine hw.2.sublist ?_
    rw [← hw']; exact sublist_rep _ (mult_pos X) X
  · intro a
    have := hw.1 a
    rw [← hw', count_expd] at this
    by_contra hc
    rw [count_eq_zero_of_not_mem hc] at this; simp at this

end expand2

end OMA.S_mo_366383

namespace OMA.S_mo_366383

section expand3
open List
variable {α : Type*} [DecidableEq α]

lemma expd_inj {X Y : List α} (hX : X ∈ QS α) (hY : Y ∈ QS α) (h : expd X = expd Y) : X = Y := by
  have t1 := sublist_rep _ (mult_pos X) X
  have t2 := sublist_rep _ (mult_pos Y) Y
  change X <+ expd X at t1
  change Y <+ expd Y at t2
  rw [h] at t1; rw [← h] at t2
  have s1 : X <+ Y := chain_sublist_rep (mult Y) Y X hX.1 t1
  have s2 : Y <+ X := chain_sublist_rep (mult X) X Y hY.1 t2
  exact s1.antisymm s2

omit [DecidableEq α] in
lemma getLast?_cons_concat (c d : α) (L : List α) : (c :: (L ++ [d])).getLast? = some d := by
  rw [← cons_append, getLast?_concat]

lemma expd_head_ne {X : List α} (hX : X ∈ QS α) : (expd X).head? ≠ (expd X).getLast? := by
  unfold expd; rw [head?_rep _ (mult_pos X), getLast?_rep _ (mult_pos X)]; exact hX.2.1

lemma expd_rot_head {X : List α} (hX : X ∈ Q1S α) :
    ((expd X).rotate 1).head? = ((expd X).rotate 1).getLast? := by
  obtain ⟨hQ, h1⟩ := hX
  cases X with
  | nil => exact absurd rfl hQ.2.1
  | cons c Z =>
    have hc : (c :: Z).count c = 1 := h1 c (by simp)
    have hm : mult (c :: Z) c = 2 := by simp [mult, hc]
    unfold expd; rw [rep_cons, hm]
    simp only [replicate_succ, replicate_zero, cons_append, nil_append, rotate_cons_succ, rotate_zero,
      getLast?_cons_concat, head?_cons]

def Fexp : QS α ⊕ Q1S α → NCW α
  | Sum.inl X => ⟨expd X.1, expd_mem X.2⟩
  | Sum.inr X => ⟨(expd X.1).rotate 1, NCW_rotate (expd_mem X.2.1) 1⟩

lemma Fexp_inj : Function.Injective (Fexp (α := α)) := by
  rintro (X | X) (Y | Y) h <;> simp only [Fexp, Subtype.mk.injEq] at h
  · exact congrArg Sum.inl (Subtype.ext (expd_inj X.2 Y.2 h))
  · exact absurd (h ▸ expd_rot_head Y.2) (expd_head_ne X.2)
  · exact absurd (h ▸ expd_rot_head X.2) (expd_head_ne Y.2)
  · rw [rotate_eq_rotate] at h
    exact congrArg Sum.inr (Subtype.ext (expd_inj X.2.1 Y.2.1 h))

lemma Fexp_surj (a b : α) (hab : a ≠ b) : Function.Surjective (Fexp (α := α)) := by
  rintro ⟨w, hw⟩
  by_cases hne : w.head? ≠ w.getLast?
  · obtain ⟨X, hX, rfl⟩ := collapse hw hne
    exact ⟨Sum.inl ⟨X, hX⟩, rfl⟩
  push Not at hne
  -- w = c :: r' ++ [c]
  have hwa : a ∈ w := count_pos_iff.mp (by rw [hw.1 a]; omega)
  have hwb : b ∈ w := count_pos_iff.mp (by rw [hw.1 b]; omega)
  obtain ⟨c, r, rfl⟩ : ∃ c r, w = c :: r := by
    cases w with
    | nil => simp at hwa
    | cons c r => exact ⟨c, r, rfl⟩
  rcases eq_nil_or_concat' r with hr | ⟨r', d, rfl⟩
  · subst hr; have := hw.1 c; simp at this
  have hdc : d = c := by
    rw [getLast?_cons_concat, head?_cons] at hne; exact (Option.some_injective _ hne).symm
  subst hdc
  have hcr' : d ∉ r' := by
    intro hm
    have := hw.1 d
    have h2 : 1 ≤ r'.count d := count_pos_iff.mpr hm
    simp [count_append] at this; omega
  set w' := d :: d :: r' with hw'
  have hrot : w'.rotate 1 = d :: (r' ++ [d]) := by simp [hw', rotate_cons_succ]
  have hw'mem : w' ∈ NCW α := by
    have e : (d :: (r' ++ [d])).rotate (w'.length - 1) = w' := by
      rw [← hrot, rotate_rotate, show 1 + (w'.length - 1) = w'.length by simp [hw']; omega, rotate_length]
    rw [← e]; exact NCW_rotate hw _
  have hr'ne : r' ≠ [] := by
    rintro rfl
    simp at hwa hwb; exact hab (hwa.trans hwb.symm)
  obtain ⟨r'', e, rfl⟩ : ∃ r'' e, r' = r'' ++ [e] := by
    rcases eq_nil_or_concat' r' with h | ⟨r'', e, h⟩
    · exact absurd h hr'ne
    · exact ⟨r'', e, h⟩
  have hed : e ≠ d := by intro h; apply hcr'; simp [h]
  have hne' : w'.head? ≠ w'.getLast? := by
    rw [hw', show d :: d :: (r'' ++ [e]) = d :: ((d :: r'') ++ [e]) from rfl, getLast?_cons_concat,
      head?_cons]
    intro h; exact hed (Option.some_injective _ h).symm
  obtain ⟨X, hX, hXw⟩ := collapse hw'mem hne'
  have hXh : X.head? = some d := by
    rw [← head?_rep (mult X) (mult_pos X) X]; unfold expd at hXw; rw [hXw, hw']; rfl
  obtain ⟨Z, rfl⟩ : ∃ Z, X = d :: Z := by
    cases X with
    | nil => simp at hXh
    | cons x Z => simp at hXh; exact ⟨Z, by rw [hXh]⟩
  have hcount : (d :: Z).count d = 1 := by
    by_contra hc
    have hm : mult (d :: Z) d = 1 := by unfold mult; rw [if_neg hc]
    unfold expd at hXw; rw [rep_cons, hm] at hXw
    simp [hw'] at hXw
    have hZ : Z.head? = some d := by
      rw [← head?_rep (mult (d :: Z)) (mult_pos _) Z, hXw]; simp
    have hch := hX.1
    cases Z with
    | nil => simp at hZ
    | cons z Z =>
      simp at hZ; subst hZ
      simp [isChain_cons_cons] at hch
  refine ⟨Sum.inr ⟨d :: Z, hX, fun x hx => ?_⟩, ?_⟩
  · simp at hx; subst hx; exact hcount
  · simp only [Fexp, Subtype.mk.injEq]
    rw [hXw, hrot]

lemma card_NCW (a b : α) (hab : a ≠ b) [Finite (NCW α)] :
    Nat.card (NCW α) = Nat.card (QS α) + Nat.card (Q1S α) := by
  have hb : Function.Bijective (Fexp (α := α)) := ⟨Fexp_inj, Fexp_surj a b hab⟩
  haveI : Finite (QS α ⊕ Q1S α) := Finite.of_injective _ Fexp_inj
  haveI : Finite (QS α) := Finite.of_injective (Sum.inl : QS α → QS α ⊕ Q1S α) Sum.inl_injective
  haveI : Finite (Q1S α) := Finite.of_injective (Sum.inr : Q1S α → QS α ⊕ Q1S α) Sum.inr_injective
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective _ hb)).symm

end expand3

end OMA.S_mo_366383


namespace OMA.S_mo_366383
open List Nat

section ncount
variable {α : Type*} [DecidableEq α]

def NC (S : Finset α) : Set (List α) :=
  {w | (∀ a, w.count a = if a ∈ S then 2 else 0) ∧ NCL w}

lemma NCL_append' {l1 l2 : List α} (h1 : NCL l1) (h2 : NCL l2) (hd : ∀ x, x ∈ l1 → x ∉ l2) :
    NCL (l1 ++ l2) := by
  refine ⟨fun a b hs => ?_, fun x => ?_⟩
  · obtain ⟨r1, r2, he, s1, s2⟩ := sublist_append_iff.mp hs
    have mem1 : ∀ x ∈ r1, x ∈ l1 := fun x hx => s1.subset hx
    have mem2 : ∀ x ∈ r2, x ∈ l2 := fun x hx => s2.subset hx
    rcases r1 with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, r1⟩⟩⟩⟩⟩ <;> simp at he
    · subst he; exact h2.1 a b s2
    · obtain ⟨rfl, rfl⟩ := he; exact hd a (mem1 a (by simp)) (mem2 a (by simp))
    · obtain ⟨rfl, rfl, rfl⟩ := he; exact hd a (mem1 a (by simp)) (mem2 a (by simp))
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := he; exact hd b (mem1 b (by simp)) (mem2 b (by simp))
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he; exact h1.1 _ _ s1
  · rw [count_append]
    by_cases hx : x ∈ l1
    · rw [count_eq_zero_of_not_mem (hd x hx)]; simpa using h1.2 x
    · rw [count_eq_zero_of_not_mem hx]; simpa using h2.2 x

lemma NCL_pair (a : α) : NCL [a, a] := by
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · have := h.length_le; simp at this
  · exact (count_le_length).trans (by simp)

lemma NCL_wrap {a : α} {u : List α} (hu : NCL u) (ha : a ∉ u) : NCL (a :: (u ++ [a])) := by
  have h1 : NCL (u ++ [a, a]) := NCL_append' hu (NCL_pair a) (fun x hx hx' => by
    simp at hx'; subst hx'; exact ha hx)
  have h2 : (a :: (u ++ [a])).rotate 1 = u ++ [a, a] := by simp [rotate_cons_succ]
  have h3 := NCL_rotate h1 ((a :: (u ++ [a])).length - 1)
  rw [← h2, rotate_rotate, show 1 + ((a :: (u ++ [a])).length - 1) = (a :: (u ++ [a])).length by simp; omega,
    rotate_length] at h3
  exact h3


lemma NC_mem_build {S : Finset α} {a : α} (ha : a ∈ S) {T : Finset α} (hT : T ⊆ S.erase a)
    {u v : List α} (hu : u ∈ NC T) (hv : v ∈ NC (S.erase a \ T)) :
    a :: (u ++ a :: v) ∈ NC S := by
  have hcu := hu.1
  have hcv := hv.1
  have hau : a ∉ u := by
    intro h; have := hcu a; rw [if_neg (fun h' => by simpa using hT h')] at this
    exact (count_pos_iff.mpr h).ne' this
  have hav : a ∉ v := by
    intro h; have := hcv a; rw [if_neg (by simp)] at this
    exact (count_pos_iff.mpr h).ne' this
  refine ⟨fun x => ?_, ?_⟩
  · rw [count_cons, count_append, count_cons, hcu x, hcv x]
    by_cases hxa : x = a
    · subst hxa
      have : x ∉ T := fun h' => by simpa using hT h'
      simp [this, ha]
    · have := @hT x
      by_cases hxT : x ∈ T
      · have := this hxT; simp at this; simp [hxT, hxa, Ne.symm hxa, this.2]
      · by_cases hxS : x ∈ S <;> simp [hxT, hxa, Ne.symm hxa, hxS]
  · have e : a :: (u ++ a :: v) = (a :: (u ++ [a])) ++ v := by simp
    rw [e]
    refine NCL_append' (NCL_wrap hu.2 hau) hv.2 (fun x hx hxv => ?_)
    simp at hx
    rcases hx with rfl | hx | rfl
    · exact hav hxv
    · have h1 : x ∈ T := by
        by_contra hc; have := hcu x; rw [if_neg hc] at this; exact (count_pos_iff.mpr hx).ne' this
      have := hcv x; rw [if_neg (by simp [h1])] at this; exact (count_pos_iff.mpr hxv).ne' this
    · exact hav hxv

abbrev DS (S : Finset α) :=
  Σ a : S, Σ T : ((S.erase a.1).powerset), NC T.1 × NC (S.erase a.1 \ T.1)

def FD (S : Finset α) : DS S → NC S := fun x =>
  ⟨x.1.1 :: (x.2.2.1.1 ++ x.1.1 :: x.2.2.2.1),
    NC_mem_build x.1.2 (Finset.mem_powerset.mp x.2.1.2) x.2.2.1.2 x.2.2.2.2⟩

lemma notin_of_NC {S T : Finset α} {a : α} (hT : T ⊆ S.erase a) {u : List α} (hu : u ∈ NC T) :
    a ∉ u := by
  intro h; have := hu.1 a; rw [if_neg (fun h' => by simpa using hT h')] at this
  exact (count_pos_iff.mpr h).ne' this

lemma FD_inj (S : Finset α) : Function.Injective (FD S) := by
  rintro ⟨⟨a, ha⟩, ⟨T, hT⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨a', ha'⟩, ⟨T', hT'⟩, ⟨u', hu'⟩, ⟨v', hv'⟩⟩ h
  simp only [FD, Subtype.mk.injEq, cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hau : a ∉ u := notin_of_NC (Finset.mem_powerset.mp hT) hu
  have hav : a ∉ v := notin_of_NC (T := S.erase a \ T) (by intro x; simp; tauto) hv
  obtain ⟨rfl, -, rfl⟩ := (append_cons_inj_of_notMem hau hav).mp h
  obtain rfl : T = T' := by
    ext x
    have e1 := hu.1 x; have e2 := hu'.1 x
    constructor
    · intro hx; rw [if_pos hx] at e1; rw [e1] at e2; by_contra hc; rw [if_neg hc] at e2; simp at e2
    · intro hx; rw [if_pos hx] at e2; rw [e2] at e1; by_contra hc; rw [if_neg hc] at e1; simp at e1
  rfl


lemma count_build (a x : α) (u v : List α) :
    (a :: (u ++ a :: v)).count x = u.count x + v.count x + (if x = a then 2 else 0) := by
  simp only [count_cons, count_append, beq_iff_eq]
  by_cases h : x = a
  · subst h; simp; omega
  · simp [h, Ne.symm h]

lemma FD_surj (S : Finset α) (hS : S.Nonempty) : Function.Surjective (FD S) := by
  rintro ⟨w, hw⟩
  obtain ⟨s, hs⟩ := hS
  have hcw := hw.1
  cases w with
  | nil => have := hcw s; simp [hs] at this
  | cons a r =>
    have haS : a ∈ S := by
      by_contra hc; have := hcw a; rw [if_neg hc] at this; simp at this
    have hra : r.count a = 1 := by have := hcw a; rw [if_pos haS, count_cons_self] at this; omega
    obtain ⟨u, v, rfl⟩ := append_of_mem (count_pos_iff.mp (show 0 < r.count a by omega))
    have hra' := hra
    rw [count_append, count_cons_self] at hra'
    have hau : a ∉ u := fun h => by have := count_pos_iff.mpr h; omega
    have hav : a ∉ v := fun h => by have := count_pos_iff.mpr h; omega
    have hdisj : ∀ x ∈ u, x ∉ v := by
      intro x hxu hxv
      apply hw.2.1 a x
      exact ((singleton_sublist.mpr hxu).append ((singleton_sublist.mpr hxv).cons_cons a)).cons_cons a
    have hc : ∀ x, u.count x + v.count x + (if x = a then 2 else 0) = if x ∈ S then 2 else 0 := by
      intro x; rw [← count_build]; exact hcw x
    have hT : u.toFinset ⊆ S.erase a := by
      intro x hx
      rw [mem_toFinset] at hx
      have hxa : x ≠ a := fun h => hau (h ▸ hx)
      have := hc x; have := count_pos_iff.mpr hx
      rw [if_neg hxa] at *
      simp only [Finset.mem_erase]; refine ⟨hxa, ?_⟩
      by_contra hxS; rw [if_neg hxS] at *; omega
    have hsub : a :: (u ++ a :: v) = (a :: u) ++ (a :: v) := rfl
    have hu : u ∈ NC u.toFinset := by
      refine ⟨fun x => ?_, hw.2.sublist ((sublist_append_left u (a :: v)).cons a)⟩
      by_cases hx : x ∈ u
      · rw [if_pos (mem_toFinset.mpr hx)]
        have hxa : x ≠ a := fun h => hau (h ▸ hx)
        have h1 := hc x
        rw [if_neg hxa, count_eq_zero_of_not_mem (hdisj x hx)] at h1
        have : x ∈ S := (Finset.mem_erase.mp (hT (mem_toFinset.mpr hx))).2
        rw [if_pos this] at h1; omega
      · rw [if_neg (by simpa using hx), count_eq_zero_of_not_mem hx]
    have hv : v ∈ NC (S.erase a \ u.toFinset) := by
      refine ⟨fun x => ?_, hw.2.sublist (((sublist_cons_self a v).trans
        (sublist_append_right u (a :: v))).cons a)⟩
      by_cases hx : x ∈ u
      · rw [if_neg (by simp [hx]), count_eq_zero_of_not_mem (hdisj x hx)]
      · have h1 := hc x
        rw [count_eq_zero_of_not_mem hx] at h1
        by_cases hxa : x = a
        · subst hxa; rw [if_neg (by simp), count_eq_zero_of_not_mem hav]
        · rw [if_neg hxa] at h1
          by_cases hxS : x ∈ S
          · rw [if_pos hxS] at h1; rw [if_pos (by simp [hxa, hxS, hx])]; omega
          · rw [if_neg hxS] at h1; rw [if_neg (by simp [hxS])]; omega
    exact ⟨⟨⟨a, haS⟩, ⟨u.toFinset, Finset.mem_powerset.mpr hT⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩

lemma NC_empty : NC (∅ : Finset α) = {[]} := by
  ext w
  simp only [NC, Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.notMem_empty, if_false]
  constructor
  · rintro ⟨h, -⟩
    apply eq_nil_iff_forall_not_mem.mpr
    intro x hx; have := h x; have := count_pos_iff.mpr hx; omega
  · rintro rfl; refine ⟨fun x => by simp, fun a b h => ?_, fun x => by simp⟩
    have := h.length_le; simp at this

lemma len_le_of_NCL [Fintype α] {l : List α} (h : NCL l) : l.length ≤ 2 * Fintype.card α := by
  rw [← sum_toFinset_count_eq_length]
  calc ∑ a ∈ l.toFinset, l.count a ≤ ∑ a ∈ l.toFinset, 2 := Finset.sum_le_sum (fun a _ => h.2 a)
    _ = 2 * l.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * Fintype.card α := by have := Finset.card_le_univ l.toFinset; omega

instance NC_finite [Fintype α] (S : Finset α) : Finite (NC S) := by
  apply Set.Finite.to_subtype
  exact (List.finite_length_le (α := α) (2 * Fintype.card α)).subset (fun l hl => len_le_of_NCL hl.2)

theorem card_NC [Fintype α] : ∀ k (S : Finset α), S.card = k → Nat.card (NC S) = k ! * catalan k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hS
  rcases k with _ | m
  · rw [Finset.card_eq_zero.mp hS, NC_empty]; simp
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨FD_inj S, FD_surj S hne⟩)]
    rw [Nat.card_sigma]
    have inner : ∀ a ∈ S, Nat.card (Σ T : ((S.erase a).powerset), NC T.1 × NC (S.erase a \ T.1)) =
        m ! * catalan (m + 1) := by
      intro a ha
      have hm : (S.erase a).card = m := by rw [Finset.card_erase_of_mem ha, hS]; rfl
      rw [Nat.card_sigma]
      simp only [Nat.card_prod]
      rw [Finset.sum_coe_sort (S.erase a).powerset
        (fun T => Nat.card (NC T) * Nat.card (NC (S.erase a \ T)))]
      rw [Finset.sum_congr rfl (g := fun T => (T.card ! * catalan T.card) *
          ((m - T.card) ! * catalan (m - T.card))) (fun T hT => by
        have hTs := Finset.mem_powerset.mp hT
        have hTc : T.card ≤ m := hm ▸ Finset.card_le_card hTs
        rw [ih T.card (by omega) T rfl, ih (m - T.card) (by omega) _
          (by rw [Finset.card_sdiff_of_subset hTs, hm])])]
      rw [Finset.sum_powerset_apply_card (fun i => (i ! * catalan i) * ((m - i) ! * catalan (m - i))), hm]
      rw [catalan_succ, ← Fin.sum_univ_eq_sum_range (fun i => m.choose i •
        ((i ! * catalan i) * ((m - i) ! * catalan (m - i)))), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : (i : ℕ) ≤ m := by omega
      have := Nat.choose_mul_factorial_mul_factorial hi
      rw [smul_eq_mul, ← this]; ring
    rw [Finset.sum_congr rfl (fun a _ => inner a.1 a.2)]
    simp [hS, Nat.factorial_succ]; ring

end ncount

end OMA.S_mo_366383


namespace OMA.S_mo_366383
open List Nat

section bridge
variable {n : ℕ}

lemma ext_lt {α : Type*} [DecidableEq α] (l : List α) (h : 0 < l.length) (i : ℕ) (hi : i < l.length) :
    ext l h i = l[i] := by simp [ext, Nat.mod_eq_of_lt hi]

lemma ext_per {α : Type*} [DecidableEq α] (l : List α) (h : 0 < l.length) (i : ℕ) :
    ext l h (i + l.length) = ext l h i := by simp [ext]

lemma cyc_of_QS {α : Type*} [DecidableEq α] {X : List α} (hpos : 0 < X.length)
    (h1 : IsChain (· ≠ ·) X) (h2 : X.head? ≠ X.getLast?)
    (i : ℕ) (hi : i < X.length) : ext X hpos i ≠ ext X hpos (i + 1) := by
  rw [ext_lt X hpos i hi]
  rcases Nat.lt_or_ge (i + 1) X.length with h | h
  · rw [ext_lt X hpos (i + 1) h]; exact List.isChain_iff_getElem.mp h1 i h
  · have e : i = X.length - 1 := by omega
    subst e
    have : ext X hpos (X.length - 1 + 1) = X[0] := by
      rw [show X.length - 1 + 1 = 0 + X.length by omega, ext_per, ext_lt X hpos 0 hpos]
    rw [this]
    intro h'
    apply h2
    rw [List.getLast?_eq_getElem?, getElem?_eq_getElem (by omega), List.head?_eq_getElem?,
      getElem?_eq_getElem hpos, h']

lemma QS_of_cyc {α : Type*} [DecidableEq α] {X : List α} (hpos : 0 < X.length)
    (h : ∀ i, i < X.length → ext X hpos i ≠ ext X hpos (i + 1)) :
    IsChain (· ≠ ·) X ∧ X.head? ≠ X.getLast? := by
  constructor
  · rw [List.isChain_iff_getElem]; intro i hi
    have := h i (by omega)
    rwa [ext_lt X hpos i (by omega), ext_lt X hpos (i + 1) hi] at this
  · rw [List.getLast?_eq_getElem?, getElem?_eq_getElem (by omega), List.head?_eq_getElem?,
      getElem?_eq_getElem hpos]
    intro h'
    have := h (X.length - 1) (by omega)
    rw [show X.length - 1 + 1 = 0 + X.length by omega, ext_per, ext_lt X hpos 0 hpos,
      ext_lt X hpos _ (by omega)] at this
    exact this (Option.some_injective _ h').symm

lemma trans_inj' {α : Type*} {W : ℕ → α} {m : ℕ} (hW : ∀ i, W (i + m) = W i) (hg : Good W m)
    {i j : ℕ} (hi : i < m) (hj : j < m)
    (hne : W i ≠ W (i + 1)) (h1 : W i = W j) (h2 : W (i + 1) = W (j + 1)) : i = j := by
  have key : ∀ i j, i < j → j < m → W i ≠ W (i + 1) → W i = W j → W (i + 1) = W (j + 1) → False := by
    intro i j hij hj hne h1 h2
    rcases Nat.lt_or_ge (j + 1) m with hj1 | hj1
    · exact hg i (i + 1) j (j + 1) (by omega) (by omega) (by omega) hj1 h1 h2
    · have hjm : j + 1 = m := by omega
      have hW0 : W (j + 1) = W 0 := by rw [hjm]; simpa using hW 0
      have hi0 : i ≠ 0 := by
        rintro rfl; exact hne (h2.trans hW0).symm
      have hij1 : i + 1 ≠ j := by
        intro h; apply hne; rw [h1, h]
      exact hg 0 i (i + 1) j (by omega) (by omega) (by omega) hj (h2.trans hW0).symm h1
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj hne h1 h2).elim
  · exact h
  · exact (key j i h hi (by rwa [← h1, ← h2]) h1.symm h2.symm).elim

def grL (X : List (Fin n)) : Digraph (Fin n) :=
  ⟨fun a b => ∃ i, ∃ hi : i < X.length, X[i] = a ∧
    X[(i + 1) % X.length]'(Nat.mod_lt _ (by omega)) = b⟩

lemma grL_adj {X : List (Fin n)} (hpos : 0 < X.length) (a b : Fin n) :
    (grL X).Adj a b ↔ ∃ i, i < X.length ∧ ext X hpos i = a ∧ ext X hpos (i + 1) = b := by
  constructor
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, hi, by rw [ext_lt X hpos i hi]; exact h1, h2⟩
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, hi, by rw [← ext_lt X hpos i hi]; exact h1, h2⟩

def sX (X : List (Fin n)) (hpos : 0 < X.length) : Fin X.length → Arc (grL X) := fun i =>
  ⟨(ext X hpos i, ext X hpos (i + 1)), (grL_adj hpos _ _).mpr ⟨i, i.2, rfl, rfl⟩⟩

lemma sX_bij {X : List (Fin n)} (hX : X ∈ QS (Fin n)) (hpos : 0 < X.length) :
    Function.Bijective (sX X hpos) := by
  constructor
  · intro i j h
    simp only [sX, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Fin.ext (trans_inj' (W := ext X hpos) (ext_per X hpos) (good_of_NCL hpos hX.2.2.1)
      i.2 j.2 (cyc_of_QS hpos hX.1 hX.2.1 i i.2) h.1 h.2)
  · rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨i, hi, rfl, rfl⟩ := (grL_adj hpos a b).mp hab
    exact ⟨⟨i, hi⟩, rfl⟩

noncomputable def tourX {X : List (Fin n)} (hX : X ∈ QS (Fin n)) (hpos : 0 < X.length) :
    Fin X.length ≃ Arc (grL X) := Equiv.ofBijective _ (sX_bij hX hpos)

lemma tourX_tour {X : List (Fin n)} (hX : X ∈ QS (Fin n)) (hpos : 0 < X.length) :
    IsEulerianTour (grL X) (tourX hX hpos) := by
  intro i
  simp only [tourX, Equiv.ofBijective_apply, sX]
  rw [finRotate_val]
  simp [ext]

lemma TX_tourX {X : List (Fin n)} (hX : X ∈ QS (Fin n)) (hpos : 0 < X.length) :
    TX (tourX hX hpos) hpos = ext X hpos := by
  funext k
  simp only [TX, tourX, Equiv.ofBijective_apply, sX]
  simp [ext]

lemma QS_pos {α : Type*} [DecidableEq α] {X : List α} (hX : X ∈ QS α) : 0 < X.length := by
  rcases X with _ | ⟨a, X⟩
  · exact absurd rfl hX.2.1
  · simp

lemma grL_counted {X : List (Fin n)} (hX : X ∈ QS (Fin n)) : grL X ∈ Counted n := by
  have hpos := QS_pos hX
  refine ⟨fun v hv => ?_, fun v => ?_, ?_⟩
  · obtain ⟨i, hi, h1, h2⟩ := (grL_adj hpos v v).mp hv
    exact cyc_of_QS hpos hX.1 hX.2.1 i hi (h1.trans h2.symm)
  · obtain ⟨i, hi, hv⟩ := List.getElem_of_mem (hX.2.2.2 v)
    exact ⟨ext X hpos (i + 1), Or.inl ((grL_adj hpos _ _).mpr ⟨i, hi, by rw [ext_lt X hpos i hi, hv], rfl⟩)⟩
  · refine ⟨X.length, tourX hX hpos, tourX_tour hX hpos, fun t' ht' => ?_⟩
    apply rot_of_succ
    apply succ_eq _ _ (tourX_tour hX hpos) ht' hpos
    rw [TX_tourX]; exact good_of_NCL hpos hX.2.2.1

end bridge

end OMA.S_mo_366383


namespace OMA.S_mo_366383
open List Nat

section bridge2
variable {n : ℕ}

lemma uniq_any {G : Digraph (Fin n)} (hG : HasUniqueEulerianTour G) {q : ℕ} (s : Fin q ≃ Arc G)
    (hs : IsEulerianTour G s) :
    ∀ t' : Fin q ≃ Arc G, IsEulerianTour G t' → ∃ k : ℕ, ∀ i, t' i = s ((finRotate q ^ k) i) := by
  obtain ⟨q0, t, ht, hu⟩ := hG
  obtain rfl : q0 = q := Fin.equiv_iff_eq.mp ⟨t.trans s.symm⟩
  intro t' ht'
  obtain ⟨a, ha⟩ := hu t' ht'
  obtain ⟨b, hb⟩ := hu s hs
  rcases Nat.eq_zero_or_pos q0 with hq | hq
  · subst hq; exact ⟨0, fun i => i.elim0⟩
  refine ⟨a + q0 - b % q0, fun i => ?_⟩
  rw [ha, hb]; congr 1; apply Fin.ext
  simp only [finRotate_pow_val]
  have h1 := Nat.mod_add_div b q0
  have h2 := Nat.mod_lt b hq
  rw [Nat.mod_add_mod]
  have : i.val + (a + q0 - b % q0) + b = (i.val + a) + q0 * (b / q0 + 1) := by
    rw [mul_add, mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left]

def Ls {G : Digraph (Fin n)} {q : ℕ} (s : Fin q ≃ Arc G) : List (Fin n) :=
  List.ofFn (fun i => (s i).1.1)

lemma Ls_length {G : Digraph (Fin n)} {q : ℕ} (s : Fin q ≃ Arc G) : (Ls s).length = q := by
  simp [Ls]

lemma ext_Ls {G : Digraph (Fin n)} {q : ℕ} (s : Fin q ≃ Arc G) (hq : 0 < q) (hpos : 0 < (Ls s).length) :
    ext (Ls s) hpos = TX s hq := by
  funext k
  simp [ext, TX, Ls]

lemma Ls_mem {G : Digraph (Fin n)} (hG : G ∈ Counted n) {q : ℕ} (s : Fin q ≃ Arc G)
    (hs : IsEulerianTour G s) (hq : 0 < q) :
    Ls s ∈ QS (Fin n) ∧ grL (Ls s) = G := by
  obtain ⟨hloop, hiso, huniq⟩ := hG
  have hlen := Ls_length s
  have hpos : 0 < (Ls s).length := by omega
  have hE := ext_Ls s hq hpos
  have hgood : Good (TX s hq) q := good_of_unique s hs hq (uniq_any huniq s hs)
  have hcyc : ∀ i, i < (Ls s).length → ext (Ls s) hpos i ≠ ext (Ls s) hpos (i + 1) := by
    intro i hi
    rw [hE]
    have e1 := tour_tail' s hq ⟨i, by omega⟩
    have e2 := tour_head' s hs hq ⟨i, by omega⟩
    simp only at e1 e2
    rw [← e1, ← e2]
    intro h
    have := (s ⟨i, by omega⟩).2
    rw [h] at this
    exact hloop _ this
  have hmem : ∀ j : Fin q, (s j).1.1 ∈ Ls s := fun j => by
    simp only [Ls, List.mem_ofFn]; exact ⟨j, rfl⟩
  obtain ⟨hch, hhl⟩ := QS_of_cyc hpos hcyc
  refine ⟨⟨hch, hhl, NCL_of_good hpos (by rw [hE, hlen]; exact hgood), fun v => ?_⟩, ?_⟩
  · obtain ⟨w, hw | hw⟩ := hiso v
    · have := hmem (s.symm ⟨(v, w), hw⟩); simpa using this
    · have := hmem (finRotate q (s.symm ⟨(w, v), hw⟩))
      rw [← hs] at this; simpa using this
  · apply Digraph.ext; funext a b; apply propext
    rw [grL_adj hpos, hE]
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      have e1 := tour_tail' s hq ⟨i, by omega⟩
      have e2 := tour_head' s hs hq ⟨i, by omega⟩
      simp only at e1 e2
      rw [← e1] at h1; rw [← e2] at h2
      have := (s ⟨i, by omega⟩).2
      rw [h1, h2] at this; exact this
    · intro h
      set j := s.symm ⟨(a, b), h⟩
      have e1 := tour_tail' s hq j
      have e2 := tour_head' s hs hq j
      refine ⟨j.1, by omega, ?_, ?_⟩
      · rw [← e1]; simp [j]
      · rw [← e2]; simp [j]

def rotT {G : Digraph (Fin n)} {q : ℕ} (t : Fin q ≃ Arc G) (k : ℕ) : Fin q ≃ Arc G :=
  (finRotate q ^ k).trans t

lemma rot_comm {q : ℕ} (k : ℕ) (i : Fin q) :
    finRotate q ((finRotate q ^ k) i) = (finRotate q ^ k) (finRotate q i) := by
  rw [← Equiv.Perm.mul_apply, (Commute.self_pow (finRotate q) k).eq]; rfl

lemma rotT_tour {G : Digraph (Fin n)} {q : ℕ} (t : Fin q ≃ Arc G) (ht : IsEulerianTour G t) (k : ℕ) :
    IsEulerianTour G (rotT t k) := by
  intro i
  simp only [rotT, Equiv.trans_apply]
  rw [ht, rot_comm]

lemma Ls_rotT {G : Digraph (Fin n)} {q : ℕ} (t : Fin q ≃ Arc G) (k : ℕ) :
    Ls (rotT t k) = (Ls t).rotate k := by
  apply List.ext_getElem
  · simp [Ls]
  · intro i h1 h2
    rw [List.getElem_rotate]
    simp only [Ls, List.getElem_ofFn, rotT, Equiv.trans_apply]
    congr 3
    apply Fin.ext
    rw [finRotate_pow_val]; simp

lemma Ls_inj {G : Digraph (Fin n)} {q : ℕ} (s1 s2 : Fin q ≃ Arc G) (h1 : IsEulerianTour G s1)
    (h2 : IsEulerianTour G s2) (h : Ls s1 = Ls s2) : s1 = s2 := by
  have ht : ∀ i, (s1 i).1.1 = (s2 i).1.1 := by
    intro i
    have := congrArg (fun l => l[i.1]?) h
    simpa [Ls] using this
  refine Equiv.ext fun i => Subtype.ext (Prod.ext (ht i) ?_)
  rw [h1, h2, ht]

end bridge2

end OMA.S_mo_366383


namespace OMA.S_mo_366383
open Nat

lemma arith (n N : ℕ) (hn : 2 ≤ n) (h : (n)! * catalan n = 2 * n * N) :
    N = (n - 1)! * catalan n / 2 ∧ N = (2 * n - 1).descFactorial (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have h1 : (m + 1)! = (m + 1) * (m)! := Nat.factorial_succ m
  have h2 : (m)! * catalan (m + 1) = 2 * N := by
    rw [h1] at h
    have : (m + 1) * ((m)! * catalan (m + 1)) = (m + 1) * (2 * N) := by rw [← mul_assoc, h]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  refine ⟨by rw [h2]; simp, ?_⟩
  have hc := succ_mul_catalan_eq_centralBinom (m + 1)
  have hb : (m + 1).centralBinom * (m + 1)! * (m + 1)! = (2 * (m + 1))! := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
    rwa [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at this
  have hd := Nat.factorial_mul_descFactorial (show m - 1 ≤ 2 * (m + 1) - 1 by omega)
  rw [show 2 * (m + 1) - 1 - (m - 1) = m + 2 by omega] at hd
  have he : (2 * (m + 1))! = (2 * m + 2) * (2 * (m + 1) - 1)! := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; simp
  have hf : (m + 2)! = (m + 2) * (m + 1) * (m)! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  -- (m+2)! * N * 2 = 2 (2m+1)!
  have key : (m + 2)! * (2 * N) = 2 * (2 * (m + 1) - 1)! := by
    rw [← h2, hf]
    have : (m + 1) * ((m + 2) * (m + 1) * (m)! * ((m)! * catalan (m + 1))) =
        (m + 1) * (2 * (2 * (m + 1) - 1)!) := by
      have e : (m + 1) * ((m + 2) * (m + 1) * (m)! * ((m)! * catalan (m + 1))) =
          ((m + 2) * catalan (m + 1)) * ((m + 1) * (m)!) * ((m + 1) * (m)!) := by ring
      rw [e, hc, ← h1, hb, he]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  rw [← hd] at key
  have : (m + 2)! * N = (m + 2)! * (2 * (m + 1) - 1).descFactorial (m - 1) := by
    have := key; nlinarith [Nat.factorial_pos (m + 2)]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) this

end OMA.S_mo_366383

namespace OMA.S_mo_366383
open List Nat

section final
variable {n : ℕ}

def wt {α : Type*} [DecidableEq α] (X : List α) : ℕ :=
  if h : 0 < X.length then mult X X[0] else 0

lemma mult_rotate {α : Type*} [DecidableEq α] (X : List α) (k : ℕ) : mult (X.rotate k) = mult X := by
  funext a; unfold mult; rw [(rotate_perm X k).count_eq]

lemma wt_rotT {G : Digraph (Fin n)} {q : ℕ} (t : Fin q ≃ Arc G) (k : Fin q) :
    wt ((Ls t).rotate k) = mult (Ls t) (t k).1.1 := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  rw [← Ls_rotT]
  have hpos : 0 < (Ls (rotT t k)).length := by rw [Ls_length]; exact hq
  unfold wt; rw [dif_pos hpos]
  have e1 : (Ls (rotT t k))[0] = (t k).1.1 := by
    have : (finRotate q ^ (k : ℕ)) ⟨0, hq⟩ = k := Fin.ext (by rw [finRotate_pow_val]; simp [Nat.mod_eq_of_lt k.2])
    simp [Ls, rotT, this]
  have e2 : mult (Ls (rotT t k)) = mult (Ls t) := by rw [Ls_rotT, mult_rotate]
  rw [e1, e2]

lemma len_expd_Ls {G : Digraph (Fin n)} {q : ℕ} (t : Fin q ≃ Arc G) :
    (expd (Ls t)).length = ∑ k : Fin q, mult (Ls t) (t k).1.1 := by
  have : ∀ X : List (Fin n), (expd X).length = (X.map (mult X)).sum := by
    intro X; simp [expd, rep, length_flatMap]
  rw [this]
  conv_lhs => rw [show (Ls t).map (mult (Ls t)) = List.ofFn (fun k => mult (Ls t) (t k).1.1) by
    rw [Ls, List.map_ofFn]; rfl]
  rw [List.sum_ofFn]

lemma expd_len {X : List (Fin n)} (hX : X ∈ QS (Fin n)) : (expd X).length = 2 * n := by
  rw [← sum_toFinset_count_eq_length]
  have : (expd X).toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr
    (fun a => mem_toFinset.mpr (count_pos_iff.mp (by rw [(expd_mem hX).1 a]; omega)))
  rw [this, Finset.sum_congr rfl (fun a _ => (expd_mem hX).1 a)]; simp [mul_comm]

open Classical in
lemma fibre_sum (hn : 0 < n) {G : Digraph (Fin n)} (hG : G ∈ Counted n) (F : Finset (List (Fin n)))
    (hF : ∀ X, X ∈ F ↔ X ∈ QS (Fin n)) :
    ∑ X ∈ F with grL X = G, wt X = 2 * n := by
  obtain ⟨q, t, ht, hu⟩ := hG.2.2
  have hq : 0 < q := by
    obtain ⟨w, hw | hw⟩ := hG.2.1 ⟨0, hn⟩
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (t.symm ⟨(⟨0, hn⟩, w), hw⟩).2
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (t.symm ⟨(w, ⟨0, hn⟩), hw⟩).2
  have hfib : F.filter (fun X => grL X = G) = Finset.univ.image (fun k : Fin q => (Ls t).rotate k) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hF]
    constructor
    · rintro ⟨hX, rfl⟩
      have hpos := QS_pos hX
      obtain rfl : X.length = q := Fin.equiv_iff_eq.mp ⟨(tourX hX hpos).trans t.symm⟩
      obtain ⟨k, hk⟩ := hu (tourX hX hpos) (tourX_tour hX hpos)
      have e : tourX hX hpos = rotT t k := Equiv.ext hk
      have hLX : Ls (tourX hX hpos) = X := by
        apply List.ext_getElem (by rw [Ls_length])
        intro i h1 h2
        simp only [Ls, List.getElem_ofFn, tourX, Equiv.ofBijective_apply, sX]
        exact ext_lt X hpos i h2
      refine ⟨⟨k % X.length, Nat.mod_lt _ hpos⟩, ?_⟩
      simp only
      rw [show k % X.length = k % (Ls t).length by rw [Ls_length], rotate_mod, ← Ls_rotT, ← e, hLX]
    · rintro ⟨k, rfl⟩
      rw [← Ls_rotT]; exact Ls_mem hG _ (rotT_tour t ht k) hq
  rw [hfib, Finset.sum_image]
  · rw [Finset.sum_congr rfl (fun k _ => wt_rotT t k)]
    rw [← len_expd_Ls, expd_len (Ls_mem hG t ht hq).1]
  · intro j _ k _ hjk
    simp only at hjk
    rw [← Ls_rotT, ← Ls_rotT] at hjk
    have := Ls_inj _ _ (rotT_tour t ht j) (rotT_tour t ht k) hjk
    have h0 := congrArg (fun s => t.symm (s ⟨0, hq⟩)) this
    simp only [rotT, Equiv.trans_apply, Equiv.symm_apply_apply] at h0
    apply Fin.ext
    have := congrArg Fin.val h0
    rw [finRotate_pow_val, finRotate_pow_val] at this
    simpa [Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt k.2] using this

instance digraph_finite : Finite (Digraph (Fin n)) := Finite.of_injective _ Digraph.adj_injective

open Classical in
lemma wt_QS {X : List (Fin n)} (hX : X ∈ QS (Fin n)) :
    wt X = 1 + if X ∈ Q1S (Fin n) then 1 else 0 := by
  rcases X with _ | ⟨a, Z⟩
  · exact absurd (QS_pos hX) (by simp)
  · simp only [wt, Q1S, Set.mem_setOf_eq, hX, true_and, head?_cons, Option.mem_def,
      Option.some.injEq, forall_eq', length_cons]
    rw [dif_pos (by omega)]
    simp only [getElem_cons_zero, mult]
    split_ifs <;> omega

theorem count_main (hn : 2 ≤ n) : Nat.card (NCW (Fin n)) = 2 * n * Nat.card (Counted n) := by
  classical
  have hQf : (QS (Fin n)).Finite := (List.finite_length_le (α := Fin n) (2 * Fintype.card (Fin n))).subset
    (fun X hX => len_le_of_NCL hX.2.2.1)
  have hQ1f : (Q1S (Fin n)).Finite := hQf.subset (fun X hX => hX.1)
  haveI : Finite (NCW (Fin n)) := ((List.finite_length_le (α := Fin n)
    (2 * Fintype.card (Fin n))).subset (fun w hw => len_le_of_NCL hw.2)).to_subtype
  rw [card_NCW (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff])]
  rw [Nat.card_eq_card_finite_toFinset hQf, Nat.card_eq_card_finite_toFinset hQ1f]
  have hC : (Counted n).Finite := Set.toFinite _
  rw [Nat.card_eq_card_finite_toFinset hC]
  set F := hQf.toFinset with hFdef
  have hFm : ∀ X, X ∈ F ↔ X ∈ QS (Fin n) := fun X => by simp [F]
  have h1 : hQ1f.toFinset = F.filter (· ∈ Q1S (Fin n)) := by
    ext X; simp only [Set.Finite.mem_toFinset, Finset.mem_filter, hFm]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  have h2 : F.card + (F.filter (· ∈ Q1S (Fin n))).card = ∑ X ∈ F, wt X := by
    rw [Finset.card_eq_sum_ones F, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun X hX => (wt_QS ((hFm X).mp hX)).symm)
  rw [h1, h2, ← Finset.sum_fiberwise_of_maps_to (g := grL) (t := hC.toFinset)
    (fun X hX => by rw [Set.Finite.mem_toFinset]; exact grL_counted ((hFm X).mp hX))]
  rw [Finset.sum_congr rfl (fun G hG => fibre_sum (by omega) ((Set.Finite.mem_toFinset hC).mp hG) F hFm)]
  simp [mul_comm]

theorem card_NCW_fin : Nat.card (NCW (Fin n)) = n ! * catalan n := by
  have : NCW (Fin n) = NC (Finset.univ : Finset (Fin n)) := by
    ext w; simp [NCW, NC]
  rw [this, card_NC n Finset.univ (by simp)]

end final

end OMA.S_mo_366383

theorem OMA.solution : type_of% @OMA.S_mo_366383.main := by
  intro n hn
  have h := OMA.S_mo_366383.count_main hn
  rw [OMA.S_mo_366383.card_NCW_fin] at h
  exact OMA.S_mo_366383.arith n _ hn h
