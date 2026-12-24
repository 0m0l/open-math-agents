import OMAReductions.R_oeis_a351413_R1_H2_R1

-- Step oeis-a351413.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a351413.R1.H2.R1
-- Credit: @chrisneeley

namespace OMA.P_oeis_a351413_R1_H2_R1_H1

open OMA.R_oeis_a351413_R1_H2_R1

/-! ### Part 1: Five standard groups of order 8 and classification -/

private def mulZ8 (a b : Fin 8) : Fin 8 := ⟨(a.val + b.val) % 8, by omega⟩
private def invZ8 (a : Fin 8) : Fin 8 := ⟨(8 - a.val) % 8, by omega⟩

private def mulZ42 (a b : Fin 8) : Fin 8 :=
  ⟨(a.val % 4 + b.val % 4) % 4 + 4 * ((a.val / 4 + b.val / 4) % 2), by omega⟩
private def invZ42 (a : Fin 8) : Fin 8 :=
  ⟨(4 - a.val % 4) % 4 + 4 * (a.val / 4), by omega⟩

private def mulZ23 (a b : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val) % 8, by omega⟩
private def invZ23 (a : Fin 8) : Fin 8 := a

private def mulD4 (a b : Fin 8) : Fin 8 :=
  ⟨(if a.val < 4 then (a.val % 4 + b.val % 4) % 4 else (a.val % 4 + 4 - b.val % 4) % 4) +
    4 * ((a.val / 4 + b.val / 4) % 2), by split_ifs <;> omega⟩
private def invD4 (a : Fin 8) : Fin 8 :=
  if a.val < 4 then ⟨(4 - a.val) % 4, by omega⟩ else a

private def mulQ8 (a b : Fin 8) : Fin 8 :=
  let sa := a.val % 2
  let ba := a.val / 2
  let sb := b.val % 2
  let bb := b.val / 2
  let s := (sa + sb) % 2
  if h1 : ba = 0 then ⟨bb * 2 + s, by omega⟩
  else if h2 : bb = 0 then ⟨ba * 2 + s, by omega⟩
  else if h3 : ba = bb then ⟨(s + 1) % 2, by omega⟩
  else if (ba == 1 && bb == 2) || (ba == 2 && bb == 3) || (ba == 3 && bb == 1) then
    ⟨(6 - ba - bb) * 2 + s, by omega⟩
  else
    ⟨(6 - ba - bb) * 2 + (s + 1) % 2, by omega⟩
private def invQ8 (a : Fin 8) : Fin 8 :=
  if a.val < 2 then a else ⟨a.val / 2 * 2 + (a.val + 1) % 2, by omega⟩


private def permQ (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨4, by omega⟩
  | 5 => ⟨6, by omega⟩
  | 6 => ⟨5, by omega⟩
  | _ => ⟨7, by omega⟩

private def q8MulIdx (x y : Fin 8) : Fin 8 :=
  if x.val < 4 then
    if y.val < 4 then ⟨(x.val + y.val) % 4, by omega⟩
    else ⟨(x.val + (y.val - 4)) % 4 + 4, by omega⟩
  else
    if y.val < 4 then ⟨((x.val - 4) + 3 * y.val) % 4 + 4, by omega⟩
    else ⟨((x.val - 4) + 3 * (y.val - 4) + 2) % 4, by omega⟩

private inductive Group5
  | Z8 | Z42 | Z23 | D4 | Q8

private def Group5.mul : Group5 → Fin 8 → Fin 8 → Fin 8
  | .Z8 => mulZ8
  | .Z42 => mulZ42
  | .Z23 => mulZ23
  | .D4 => mulD4
  | .Q8 => mulQ8

private def Group5.inv : Group5 → Fin 8 → Fin 8
  | .Z8 => invZ8
  | .Z42 => invZ42
  | .Z23 => invZ23
  | .D4 => invD4
  | .Q8 => invQ8

/-- Wrapper around Fin 8 so our Group instance never clashes with Fin 8's CommRing instance. -/
private structure G8 where
  val : Fin 8
deriving DecidableEq

private def g8Equiv : G8 ≃ Fin 8 where
  toFun := G8.val
  invFun := G8.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype G8 := Fintype.ofEquiv (Fin 8) g8Equiv.symm

private noncomputable def mkGroup (T : Fin 8 → Fin 8 → Fin 8)
    (hCol : ∀ j, Function.Bijective (fun i => T i j))
    (h0l : ∀ i, T 0 i = i) (h0r : ∀ i, T i 0 = i)
    (hAssoc : ∀ a b c, T (T a b) c = T a (T b c)) : Group G8 :=
  let invF : Fin 8 → Fin 8 := fun a => Classical.choose ((hCol a).2 0)
  have hinvL : ∀ a, T (invF a) a = 0 := fun a => Classical.choose_spec ((hCol a).2 0)
  { mul := fun x y => ⟨T x.val y.val⟩
    one := ⟨0⟩
    inv := fun x => ⟨invF x.val⟩
    mul_assoc := fun a b c => congrArg G8.mk (hAssoc a.val b.val c.val)
    one_mul := fun a => congrArg G8.mk (h0l a.val)
    mul_one := fun a => congrArg G8.mk (h0r a.val)
    inv_mul_cancel := fun a => congrArg G8.mk (hinvL a.val) }

/-- Every group of order 8 on Fin 8 (with identity 0) is isomorphic to one of the 5 standard groups. -/
private lemma classify_group8 (T : Fin 8 → Fin 8 → Fin 8)
    (hCol : ∀ j, Function.Bijective (fun i => T i j))
    (h0l : ∀ i, T 0 i = i) (h0r : ∀ i, T i 0 = i)
    (hAssoc : ∀ a b c, T (T a b) c = T a (T b c)) :
    ∃ (g : Group5) (e : Equiv.Perm (Fin 8)),
      ∀ i j, T (e i) (e j) = e (g.mul i j) := by
  let _ : Group G8 := mkGroup T hCol h0l h0r hAssoc
  have hcard : Fintype.card G8 = 8 := by
    rw [Fintype.card_congr g8Equiv, Fintype.card_fin]
  have hord_dvd : ∀ x : G8, orderOf x ∣ 8 := fun x => by
    rw [← hcard]; exact orderOf_dvd_card
  have hord_cases : ∀ x : G8, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 ∨ orderOf x = 8 := by
    intro x
    have h := hord_dvd x
    have hp : 0 < orderOf x := orderOf_pos x
    have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by omega) h
    have hmem : orderOf x ∈ ({1, 2, 4, 8} : Finset ℕ) := by
      have : ∀ n ≤ 8, n ∣ 8 → n ∈ ({1, 2, 4, 8} : Finset ℕ) := by decide
      exact this (orderOf x) hle h
    simpa using hmem
  -- Helper to lift an injective homomorphism f : Fin 8 → G8 to Equiv.Perm (Fin 8)
  have liftIso : ∀ (g : Group5) (f : Fin 8 → G8),
      Function.Injective f → (∀ i j, f i * f j = f (g.mul i j)) →
      ∃ (g' : Group5) (e : Equiv.Perm (Fin 8)), ∀ i j, T (e i) (e j) = e (g'.mul i j) := by
    intro g f hf hmul
    have hbij : Function.Bijective (fun i => (f i).val) :=
      Finite.injective_iff_bijective.mp fun i j hij => hf (by cases hfi : f i; cases hfj : f j; rw [hfi, hfj] at hij; simp_all)
    refine ⟨g, Equiv.ofBijective (fun i => (f i).val) hbij, fun i j => ?_⟩
    exact congrArg G8.val (hmul i j)
  -- Case 1: element of order 8 -> Z8
  by_cases h8 : ∃ a : G8, orderOf a = 8
  · obtain ⟨a, ha⟩ := h8
    apply liftIso .Z8 (fun i => a ^ i.val)
    · intro i j hij
      apply Fin.ext
      have h1 := pow_inj_mod.mp hij
      rw [ha] at h1; omega
    · intro i j
      rw [← pow_add]
      have ha8 : a ^ 8 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
      conv_lhs => rw [← Nat.div_add_mod (i.val + j.val) 8, pow_add, pow_mul, ha8, one_pow, one_mul]
      rfl
  · by_cases h4 : ∃ a : G8, orderOf a = 4
    · -- Case 3: max order is 4 -> Z42, D4, or Q8
      obtain ⟨a, ha⟩ := h4
      have ha4 : a ^ 4 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
      have ha2 : a ^ 2 ≠ 1 := by
        intro h; have := orderOf_dvd_of_pow_eq_one h; rw [ha] at this; omega
      have ha1 : a ≠ 1 := by
        intro h; rw [h, orderOf_one] at ha; omega
      have ha3 : a ^ 3 ≠ 1 := by
        intro h; have := orderOf_dvd_of_pow_eq_one h; rw [ha] at this; omega
      have hpow_mod4 : ∀ n, a ^ n = a ^ (n % 4) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, ha4, one_pow, one_mul]
      let H : Finset G8 := {1, a, a ^ 2, a ^ 3}
      have hH_card : H.card = 4 := by
        have h12 : (1 : G8) ≠ a := ha1.symm
        have h13 : (1 : G8) ≠ a ^ 2 := ha2.symm
        have h14 : (1 : G8) ≠ a ^ 3 := ha3.symm
        have h23 : a ≠ a ^ 2 := by intro h; apply ha1; exact mul_left_cancel (a := a) (by simpa [sq] using h.symm)
        have h24 : a ≠ a ^ 3 := by intro h; apply ha2; exact mul_left_cancel (a := a) (by simpa [pow_succ, sq, mul_assoc] using h.symm)
        have h34 : a ^ 2 ≠ a ^ 3 := by intro h; apply ha1; exact mul_left_cancel (a := a ^ 2) (by simpa [pow_succ, mul_assoc] using h.symm)
        simp [H, h12, h13, h14, h23, h24, h34]
      have hnot_all : ∃ b : G8, b ∉ H := by
        by_contra hall; push Not at hall
        have : (Finset.univ : Finset G8) ⊆ H := fun x _ => hall x
        have hle := Finset.card_le_card this
        rw [Finset.card_univ, hcard, hH_card] at hle; omega
      obtain ⟨b, hb⟩ := hnot_all
      have hpowH : ∀ k : ℕ, a ^ k ∈ H := by
        intro k; rw [hpow_mod4 k]
        have hk : k % 4 < 4 := Nat.mod_lt k (by omega)
        interval_cases (k % 4) <;> simp [H]
      have hmemH_iff : ∀ x : G8, x ∈ H ↔ ∃ k < 4, x = a ^ k := by
        intro x; constructor
        · intro hx
          simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, by simp⟩
          · exact ⟨1, by omega, by simp⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
        · rintro ⟨k, _, rfl⟩; exact hpowH k
      have hba_notH : ∀ k : ℕ, b * a ^ k ∉ H := by
        intro k hmem
        obtain ⟨m, _, hm⟩ := (hmemH_iff _).mp hmem
        apply hb
        have heq : b = a ^ (m + (4 - k % 4)) := by
          rw [pow_add, ← hm, mul_assoc, ← pow_add]
          have : k + (4 - k % 4) = 4 * (k / 4 + 1) := by omega
          rw [this, pow_mul, ha4, one_pow, mul_one]
        rw [heq]; exact hpowH _
      have hab_notH : ∀ (x : G8), x ∉ H → ∀ k : ℕ, a ^ k * x ∉ H := by
        intro x hx k hmem
        obtain ⟨m, _, hm⟩ := (hmemH_iff _).mp hmem
        apply hx
        have heq : x = a ^ ((4 - k % 4) + m) := by
          rw [pow_add, ← hm, ← mul_assoc, ← pow_add]
          have : 4 - k % 4 + k = 4 * (k / 4 + 1) := by omega
          rw [this, pow_mul, ha4, one_pow, one_mul]
        rw [heq]; exact hpowH _
      let f : Fin 8 → G8 := fun i => if i.val < 4 then a ^ i.val else a ^ (i.val - 4) * b
      have hf_inj : Function.Injective f := by
        intro i j hij
        by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
        · simp only [f, hi, hj, ↓reduceIte] at hij
          apply Fin.ext
          have := pow_inj_mod.mp hij
          rw [ha] at this; omega
        · simp only [f, hi, hj, ↓reduceIte] at hij
          exfalso; exact hab_notH b hb (j.val - 4) (hij ▸ hpowH i.val)
        · simp only [f, hi, hj, ↓reduceIte] at hij
          exfalso; exact hab_notH b hb (i.val - 4) (hij.symm ▸ hpowH j.val)
        · simp only [f, hi, hj, ↓reduceIte] at hij
          have := pow_inj_mod.mp (mul_right_cancel hij)
          rw [ha] at this; apply Fin.ext; omega
      have hf_surj : Function.Surjective f :=
        (Finite.injective_iff_surjective_of_equiv g8Equiv.symm).mp hf_inj
      have hmem_coset : ∀ x : G8, x ∉ H → ∃ k < 4, x = a ^ k * b := by
        intro x hx
        obtain ⟨i, rfl⟩ := hf_surj x
        by_cases hi : i.val < 4
        · exfalso; exact hx (by simpa [f, hi] using hpowH i.val)
        · exact ⟨i.val - 4, by omega, by simp [f, hi]⟩
      have hb2H : b * b ∈ H := by
        by_contra hnot
        obtain ⟨k, _, heq⟩ := hmem_coset (b * b) hnot
        exact hb ((mul_right_cancel heq) ▸ hpowH k)
      obtain ⟨k, hk, hba⟩ := hmem_coset (b * a) (by simpa using hba_notH 1)
      have hk13 : k = 1 ∨ k = 3 := by
        have hk0 : k ≠ 0 := by
          intro h; subst h; simp only [pow_zero, one_mul] at hba
          exact ha1 (mul_left_cancel (a := b) (by simpa using hba))
        have hk2 : k ≠ 2 := by
          intro h; subst h
          have h1 : b * a ^ 2 = a ^ 4 * b := by
            calc b * a ^ 2 = (b * a) * a := by rw [sq, mul_assoc]
              _ = (a ^ 2 * b) * a := by rw [hba]
              _ = a ^ 2 * (b * a) := by rw [mul_assoc]
              _ = a ^ 2 * (a ^ 2 * b) := by rw [hba]
              _ = a ^ 4 * b := by rw [← mul_assoc, ← pow_add]
          rw [ha4, one_mul] at h1
          exact ha2 (mul_left_cancel (a := b) (by simpa using h1))
        omega
      have hb2_ne_a : b * b ≠ a := by
        intro h
        have hb2 : b ^ 2 = a := by simpa [sq] using h
        apply h8; refine ⟨b, ?_⟩
        rcases hord_cases b with h1 | h2 | h4' | h8'
        · rw [orderOf_eq_one_iff] at h1; subst h1; simp at hb2; exact absurd hb2.symm ha1
        · have : b ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one b
          rw [hb2] at this; exact absurd this ha1
        · have : b ^ 4 = 1 := by rw [← h4']; exact pow_orderOf_eq_one b
          have : a ^ 2 = 1 := by rw [← hb2, ← pow_mul]; exact this
          exact absurd this ha2
        · exact h8'
      have hb2_ne_a3 : b * b ≠ a ^ 3 := by
        intro h
        have hb2 : b ^ 2 = a ^ 3 := by simpa [sq] using h
        apply h8; refine ⟨b, ?_⟩
        rcases hord_cases b with h1 | h2 | h4' | h8'
        · rw [orderOf_eq_one_iff] at h1; subst h1; simp at hb2; exact absurd hb2.symm ha3
        · have : b ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one b
          rw [hb2] at this; exact absurd this ha3
        · have : b ^ 4 = 1 := by rw [← h4']; exact pow_orderOf_eq_one b
          have h6 : a ^ 6 = 1 := by
            calc a ^ 6 = (a ^ 3) ^ 2 := by rw [← pow_mul]
              _ = (b ^ 2) ^ 2 := by rw [← hb2]
              _ = b ^ 4 := by rw [← pow_mul]
              _ = 1 := this
          have : a ^ 2 = 1 := by
            calc a ^ 2 = a ^ 4 * a ^ 2 := by rw [ha4, one_mul]
              _ = a ^ 6 := by rw [← pow_add]
              _ = 1 := h6
          exact absurd this ha2
        · exact h8'
      have hb2_cases : b * b = 1 ∨ b * b = a ^ 2 := by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hb2H
        rcases hb2H with h | h | h | h
        · exact Or.inl h
        · exact absurd h hb2_ne_a
        · exact Or.inr h
        · exact absurd h hb2_ne_a3
      rcases hk13 with rfl | rfl
      · -- k = 1: abelian -> Z42
        have hcomm : b * a = a * b := by simpa using hba
        have hex_b' : ∃ b' : G8, b' ∉ H ∧ b' * b' = 1 ∧ b' * a = a * b' := by
          rcases hb2_cases with hb2 | hb2
          · exact ⟨b, hb, hb2, hcomm⟩
          · refine ⟨a * b, by simpa using hab_notH b hb 1, ?_, ?_⟩
            · calc (a * b) * (a * b) = a * (b * a) * b := by simp [mul_assoc]
                _ = a * (a * b) * b := by rw [hcomm]
                _ = a ^ 2 * (b * b) := by simp [sq, mul_assoc]
                _ = a ^ 2 * a ^ 2 := by rw [hb2]
                _ = a ^ 4 := by rw [← pow_add]
                _ = 1 := ha4
            · calc (a * b) * a = a * (b * a) := by rw [mul_assoc]
                _ = a * (a * b) := by rw [hcomm]
        obtain ⟨b', hb', hb'2, hcomm'⟩ := hex_b'
        have hcomm'_pow : ∀ n : ℕ, b' * a ^ n = a ^ n * b' := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm', ← mul_assoc]
        let f' : Fin 8 → G8 := fun i => a ^ (i.val % 4) * b' ^ (i.val / 4)
        apply liftIso .Z42 f'
        · intro i j hij
          have hi : i.val / 4 = 0 ∨ i.val / 4 = 1 := by omega
          have hj : j.val / 4 = 0 ∨ j.val / 4 = 1 := by omega
          rcases hi with hi | hi <;> rcases hj with hj | hj
          · simp only [f', hi, hj, pow_zero, mul_one] at hij
            have := pow_inj_mod.mp hij
            rw [ha] at this; apply Fin.ext; omega
          · simp only [f', hi, hj, pow_zero, mul_one, pow_one] at hij
            exfalso; exact hab_notH b' hb' (j.val % 4) (hij ▸ hpowH (i.val % 4))
          · simp only [f', hi, hj, pow_zero, mul_one, pow_one] at hij
            exfalso; exact hab_notH b' hb' (i.val % 4) (hij.symm ▸ hpowH (j.val % 4))
          · simp only [f', hi, hj, pow_one] at hij
            have := pow_inj_mod.mp (mul_right_cancel hij)
            rw [ha] at this; apply Fin.ext; omega
        · intro i j
          have hpow_mod2 : ∀ n, b' ^ n = b' ^ (n % 2) := fun n => by
            have hb'sq : b' ^ 2 = 1 := by simpa [sq] using hb'2
            conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hb'sq, one_pow, one_mul]
          have hbc : ∀ t n, b' ^ t * a ^ n = a ^ n * b' ^ t := by
            intro t n; induction t with
            | zero => simp
            | succ t ih => rw [pow_succ, mul_assoc, hcomm'_pow, ← mul_assoc, ih, mul_assoc]
          change a ^ (i.val % 4) * b' ^ (i.val / 4) * (a ^ (j.val % 4) * b' ^ (j.val / 4)) =
            a ^ ((mulZ42 i j).val % 4) * b' ^ ((mulZ42 i j).val / 4)
          have hm1 : (mulZ42 i j).val % 4 = (i.val % 4 + j.val % 4) % 4 := by simp [mulZ42] <;> omega
          have hm2 : (mulZ42 i j).val / 4 = (i.val / 4 + j.val / 4) % 2 := by simp [mulZ42] <;> omega
          rw [hm1, hm2, mul_assoc, ← mul_assoc (b' ^ (i.val / 4)), hbc, mul_assoc, ← mul_assoc,
            ← pow_add, ← pow_add]
          rw [hpow_mod4, hpow_mod2]
      · -- k = 3: non-abelian -> D4 or Q8
        have hba_pow : ∀ n : ℕ, b * a ^ n = a ^ (3 * n) * b := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            calc b * a ^ (n + 1) = (b * a ^ n) * a := by rw [pow_succ, mul_assoc]
              _ = a ^ (3 * n) * (b * a) := by rw [ih, mul_assoc]
              _ = a ^ (3 * n) * (a ^ 3 * b) := by rw [hba]
              _ = a ^ (3 * (n + 1)) * b := by rw [← mul_assoc, ← pow_add, Nat.mul_succ]
        rcases hb2_cases with hb2 | hb2
        · -- D4
          apply liftIso .D4 f hf_inj
          intro i j
          by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
          · have hm : (mulD4 i j).val = (i.val + j.val) % 4 := by simp [mulD4, hi]; omega
            have hlt : (mulD4 i j).val < 4 := by omega
            simp only [f, Group5.mul, hi, hj, hlt, ↓reduceIte]
            rw [hm, ← pow_add]; exact hpow_mod4 _
          · have hm : (mulD4 i j).val = (i.val + (j.val - 4)) % 4 + 4 := by simp [mulD4, hi]; omega
            have hlt : ¬ (mulD4 i j).val < 4 := by omega
            simp only [f, Group5.mul, hi, hj, hlt, ↓reduceIte]
            rw [hm, Nat.add_sub_cancel, ← mul_assoc, ← pow_add, hpow_mod4]
          · have hm : (mulD4 i j).val = ((i.val - 4) + 3 * j.val) % 4 + 4 := by simp [mulD4, hi]; omega
            have hlt : ¬ (mulD4 i j).val < 4 := by omega
            simp only [f, Group5.mul, hi, hj, hlt, ↓reduceIte]
            rw [hm, Nat.add_sub_cancel, mul_assoc, hba_pow, ← mul_assoc, ← pow_add, hpow_mod4]
          · have hm : (mulD4 i j).val = ((i.val - 4) + 3 * (j.val - 4)) % 4 := by
              have : ∀ x y : Fin 8, ¬ x.val < 4 → ¬ y.val < 4 →
                (mulD4 x y).val = ((x.val - 4) + 3 * (y.val - 4)) % 4 := by decide
              exact this i j hi hj
            have hlt : (mulD4 i j).val < 4 := by omega
            simp only [f, Group5.mul, hi, hj, hlt, ↓reduceIte]
            rw [hm, mul_assoc, ← mul_assoc b, hba_pow, mul_assoc, hb2, mul_one, ← pow_add, hpow_mod4]
        · -- Q8: permute f by permQ
          have hpQ_inj : Function.Injective permQ := by decide
          apply liftIso .Q8 (fun i => f (permQ i)) (hf_inj.comp hpQ_inj)
          have hf_mul_Q : ∀ x y : Fin 8, f x * f y = f (q8MulIdx x y) := by
            intro x y
            by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4 <;> simp only [f, q8MulIdx, hx, hy, ↓reduceIte]
            · have hlt : (x.val + y.val) % 4 < 4 := Nat.mod_lt _ (by omega)
              simp only [hlt, ↓reduceIte, ← pow_add]; exact hpow_mod4 _
            · have hlt : ¬ (x.val + (y.val - 4)) % 4 + 4 < 4 := by omega
              simp only [hlt, ↓reduceIte, Nat.add_sub_cancel, ← mul_assoc, ← pow_add]; rw [hpow_mod4]
            · have hlt : ¬ ((x.val - 4) + 3 * y.val) % 4 + 4 < 4 := by omega
              simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
              rw [mul_assoc, hba_pow, ← mul_assoc, ← pow_add, hpow_mod4]
            · have hlt : ((x.val - 4) + 3 * (y.val - 4) + 2) % 4 < 4 := Nat.mod_lt _ (by omega)
              simp only [hlt, ↓reduceIte]
              rw [mul_assoc, ← mul_assoc b, hba_pow, mul_assoc, hb2, ← mul_assoc, ← pow_add, ← pow_add, hpow_mod4]
          have hq_perm : ∀ i j : Fin 8, q8MulIdx (permQ i) (permQ j) = permQ (mulQ8 i j) := by decide
          intro i j
          rw [hf_mul_Q (permQ i) (permQ j), hq_perm i j]; rfl
    · -- Case 2: Every element has order 1 or 2 -> Z2^3!
      have hsq : ∀ x : G8, x * x = 1 := by
        intro x
        rcases hord_cases x with h1 | h2 | h4' | h8'
        · rw [orderOf_eq_one_iff] at h1; simp [h1]
        · have : x ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one x
          simpa [sq] using this
        · exact absurd ⟨x, h4'⟩ h4
        · exact absurd ⟨x, h8'⟩ h8
      have hcomm : ∀ x y : G8, x * y = y * x := by
        intro x y
        calc x * y = x * y * 1 := (mul_one _).symm
          _ = x * y * (y * x * (y * x)) := by rw [hsq]
          _ = x * (y * y) * x * (y * x) := by simp [mul_assoc]
          _ = x * 1 * x * (y * x) := by rw [hsq]
          _ = x * x * (y * x) := by simp [mul_assoc]
          _ = y * x := by rw [hsq, one_mul]
      have h1 : ∃ a : G8, a ≠ 1 := by
        by_contra h; push Not at h
        have : (Finset.univ : Finset G8) ⊆ {1} := fun x _ => Finset.mem_singleton.mpr (h x)
        have hle := Finset.card_le_card this
        rw [Finset.card_univ, hcard] at hle; simp at hle
      obtain ⟨a, ha⟩ := h1
      have h2 : ∃ b : G8, b ∉ ({1, a} : Finset G8) := by
        by_contra h; push Not at h
        have : (Finset.univ : Finset G8) ⊆ {1, a} := fun x _ => h x
        have hle := (Finset.card_le_card this).trans Finset.card_le_two
        rw [Finset.card_univ, hcard] at hle; omega
      obtain ⟨b, hb⟩ := h2
      have h3 : ∃ c : G8, c ∉ ({1, a, b, a * b} : Finset G8) := by
        by_contra h; push Not at h
        have : (Finset.univ : Finset G8) ⊆ {1, a, b, a * b} := fun x _ => h x
        have hle := Finset.card_le_card this
        have h4le : ({1, a, b, a * b} : Finset G8).card ≤ 4 := by
          calc ({1, a, b, a * b} : Finset G8).card
              ≤ ({a, b, a * b} : Finset G8).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({b, a * b} : Finset G8).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({a * b} : Finset G8).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = 4 := by simp
        rw [Finset.card_univ, hcard] at hle; omega
      obtain ⟨c, hc⟩ := h3
      let f : Fin 8 → G8 := fun i =>
        a ^ (i.val % 2) * b ^ ((i.val / 2) % 2) * c ^ (i.val / 4)
      have hpow2 : ∀ (x : G8) (n : ℕ), x ^ n = x ^ (n % 2) := fun x n => by
        have hx2 : x ^ 2 = 1 := by simpa [sq] using hsq x
        conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hx2, one_pow, one_mul]
      have hcomm_pow : ∀ (x y : G8) (m n : ℕ), x ^ m * y ^ n = y ^ n * x ^ m := by
        intro x y m n
        have hx : ∀ k, x ^ k * y = y * x ^ k := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            calc x ^ (k + 1) * y = x ^ k * (x * y) := by rw [pow_succ, mul_assoc]
              _ = x ^ k * (y * x) := by rw [hcomm x y]
              _ = (x ^ k * y) * x := by rw [← mul_assoc]
              _ = (y * x ^ k) * x := by rw [ih]
              _ = y * x ^ (k + 1) := by rw [mul_assoc, pow_succ]
        induction n with
        | zero => simp
        | succ n ih =>
          calc x ^ m * y ^ (n + 1) = (x ^ m * y ^ n) * y := by rw [pow_succ, ← mul_assoc]
            _ = (y ^ n * x ^ m) * y := by rw [ih]
            _ = y ^ n * (x ^ m * y) := by rw [mul_assoc]
            _ = y ^ n * (y * x ^ m) := by rw [hx]
            _ = y ^ (n + 1) * x ^ m := by rw [← mul_assoc, ← pow_succ]
      have hf_mul : ∀ i j : Fin 8, f i * f j = f (mulZ23 i j) := by
        intro i j
        have hbits : ∀ x y : Fin 8,
            (mulZ23 x y).val % 2 = (x.val % 2 + y.val % 2) % 2 ∧
            ((mulZ23 x y).val / 2) % 2 = ((x.val / 2) % 2 + (y.val / 2) % 2) % 2 ∧
            (mulZ23 x y).val / 4 = (x.val / 4 + y.val / 4) % 2 := by decide
        obtain ⟨hb0, hb1, hb2⟩ := hbits i j
        change (a ^ (i.val % 2) * b ^ ((i.val / 2) % 2) * c ^ (i.val / 4)) *
            (a ^ (j.val % 2) * b ^ ((j.val / 2) % 2) * c ^ (j.val / 4)) =
          a ^ ((mulZ23 i j).val % 2) * b ^ (((mulZ23 i j).val / 2) % 2) * c ^ ((mulZ23 i j).val / 4)
        rw [hb0, hb1, hb2, ← hpow2 a (i.val % 2 + j.val % 2), ← hpow2 b ((i.val / 2) % 2 + (j.val / 2) % 2),
          ← hpow2 c (i.val / 4 + j.val / 4)]
        rw [pow_add, pow_add, pow_add]
        have hrearr : ∀ x1 y1 z1 x2 y2 z2 : G8,
            (x1 * y1 * z1) * (x2 * y2 * z2) = (x1 * x2) * (y1 * y2) * (z1 * z2) := by
          intro x1 y1 z1 x2 y2 z2
          calc (x1 * y1 * z1) * (x2 * y2 * z2)
              = x1 * y1 * (z1 * x2) * y2 * z2 := by simp [mul_assoc]
            _ = x1 * y1 * (x2 * z1) * y2 * z2 := by rw [hcomm z1 x2]
            _ = x1 * (y1 * x2) * (z1 * y2) * z2 := by simp [mul_assoc]
            _ = x1 * (x2 * y1) * (y2 * z1) * z2 := by rw [hcomm y1 x2, hcomm z1 y2]
            _ = (x1 * x2) * (y1 * y2) * (z1 * z2) := by simp [mul_assoc]
        exact hrearr _ _ _ _ _ _
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hker : ∀ k : Fin 8, f k = 1 → k = 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb hc
          fin_cases k
          · rfl
          · exfalso; exact ha (by simpa [f] using hk)
          · exfalso; exact hb.1 (by simpa [f] using hk)
          · exfalso; apply hb.2
            have h1 : a * b = 1 := by simpa [f] using hk
            calc b = a * (a * b) := by rw [← mul_assoc, hsq, one_mul]
              _ = a := by rw [h1, mul_one]
          · exfalso; exact hc.1 (by simpa [f] using hk)
          · exfalso; apply hc.2.1
            have h1 : a * c = 1 := by simpa [f] using hk
            calc c = a * (a * c) := by rw [← mul_assoc, hsq, one_mul]
              _ = a := by rw [h1, mul_one]
          · exfalso; apply hc.2.2.1
            have h1 : b * c = 1 := by simpa [f] using hk
            calc c = b * (b * c) := by rw [← mul_assoc, hsq, one_mul]
              _ = b := by rw [h1, mul_one]
          · exfalso; apply hc.2.2.2
            have h1 : a * b * c = 1 := by simpa [f] using hk
            calc c = (a * b) * (a * b * c) := by rw [← mul_assoc, hsq, one_mul]
              _ = a * b := by rw [h1, mul_one]
        have hprod : f (mulZ23 i j) = 1 := by rw [← hf_mul, hij, hsq]
        have h0 := hker (mulZ23 i j) hprod
        have : ∀ x y : Fin 8, mulZ23 x y = 0 → x = y := by decide
        exact this i j h0
      exact liftIso .Z23 f hf_inj hf_mul


/-! ### Part 2: Crossing count and symmetry lemmas -/

private noncomputable def crossCount (R : Fin 8 → Fin 8 → Fin 8) : ℕ :=
  Nat.card {μ : Equiv.Perm (Fin 8) // ∀ i j,
    ¬ (R j (μ j) < R i (μ j) ∧ R i (μ j) < R i (μ i))}

private lemma crossCount_relabel (R : Fin 8 → Fin 8 → Fin 8) (p q : Equiv.Perm (Fin 8)) :
    crossCount (fun i j => R (p i) (q j)) = crossCount R := by
  let e : Equiv.Perm (Fin 8) ≃ Equiv.Perm (Fin 8) :=
    { toFun := fun μ => (p.symm.trans μ).trans q
      invFun := fun ν => (p.trans ν).trans q.symm
      left_inv := fun μ => by ext x; simp
      right_inv := fun ν => by ext x; simp }
  apply Nat.card_congr (e.subtypeEquiv ?_)
  intro μ
  constructor
  · intro h i j
    simpa [e] using h (p.symm i) (p.symm j)
  · intro h i j
    simpa [e] using h (p i) (p j)

private lemma crossCount_rev_inv (g : Group5) (e : Equiv.Perm (Fin 8)) :
    crossCount (fun i j => Fin.rev (e (g.inv (g.mul i j)))) =
    crossCount (fun i j => e (g.mul i j)) := by
  have hinv_invol : ∀ x : Fin 8, g.inv (g.inv x) = x := by cases g <;> decide
  have hinv_mul : ∀ x y : Fin 8, g.inv (g.mul x y) = g.mul (g.inv y) (g.inv x) := by cases g <;> decide
  let invP : Equiv.Perm (Fin 8) :=
    { toFun := g.inv, invFun := g.inv, left_inv := hinv_invol, right_inv := hinv_invol }
  let bij : Equiv.Perm (Fin 8) ≃ Equiv.Perm (Fin 8) :=
    { toFun := fun μ => (invP.trans μ.symm).trans invP
      invFun := fun ν => (invP.trans ν.symm).trans invP
      left_inv := fun μ => by ext x; simp [invP, hinv_invol]
      right_inv := fun ν => by ext x; simp [invP, hinv_invol] }
  apply Nat.card_congr (bij.subtypeEquiv ?_)
  intro μ
  constructor
  · intro h i j ⟨h1, h2⟩
    apply h (g.inv (bij μ j)) (g.inv (bij μ i))
    have hμi : μ (g.inv (bij μ i)) = g.inv i := by simp [bij, invP, hinv_invol]
    have hμj : μ (g.inv (bij μ j)) = g.inv j := by simp [bij, invP, hinv_invol]
    have hA : g.inv (g.mul (g.inv (bij μ i)) (μ (g.inv (bij μ i)))) = g.mul i (bij μ i) := by
      rw [hμi, hinv_mul, hinv_invol, hinv_invol]
    have hB : g.inv (g.mul (g.inv (bij μ j)) (μ (g.inv (bij μ i)))) = g.mul i (bij μ j) := by
      rw [hμi, hinv_mul, hinv_invol, hinv_invol]
    have hC : g.inv (g.mul (g.inv (bij μ j)) (μ (g.inv (bij μ j)))) = g.mul j (bij μ j) := by
      rw [hμj, hinv_mul, hinv_invol, hinv_invol]
    dsimp only
    rw [hA, hB, hC]
    exact ⟨Fin.rev_lt_rev.mpr h2, Fin.rev_lt_rev.mpr h1⟩
  · intro h i j ⟨h1, h2⟩
    apply h (g.inv (μ j)) (g.inv (μ i))
    have hbi : bij μ (g.inv (μ i)) = g.inv i := by simp [bij, invP, hinv_invol]
    have hbj : bij μ (g.inv (μ j)) = g.inv j := by simp [bij, invP, hinv_invol]
    have hA : g.mul (g.inv (μ i)) (bij μ (g.inv (μ i))) = g.inv (g.mul i (μ i)) := by
      rw [hbi, ← hinv_mul]
    have hB : g.mul (g.inv (μ j)) (bij μ (g.inv (μ i))) = g.inv (g.mul i (μ j)) := by
      rw [hbi, ← hinv_mul]
    have hC : g.mul (g.inv (μ j)) (bij μ (g.inv (μ j))) = g.inv (g.mul j (μ j)) := by
      rw [hbj, ← hinv_mul]
    dsimp only
    rw [hA, hB, hC]
    exact ⟨Fin.rev_lt_rev.mp h2, Fin.rev_lt_rev.mp h1⟩

/-! ### Part 3: 64-bit SWAR DFS and soundness -/

private structure R8 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α

private def R8.get (r : R8 α) (c : Fin 8) : α :=
  match c.val with
  | 0 => r.v0
  | 1 => r.v1
  | 2 => r.v2
  | 3 => r.v3
  | 4 => r.v4
  | 5 => r.v5
  | 6 => r.v6
  | _ => r.v7

private def rowOf (R : Fin 8 → Fin 8 → Fin 8) (i : Fin 8) : R8 ℕ :=
  ⟨(R i 0).val, (R i 1).val, (R i 2).val, (R i 3).val,
   (R i 4).val, (R i 5).val, (R i 6).val, (R i 7).val⟩

private lemma rowOf_get (R : Fin 8 → Fin 8 → Fin 8) (i c : Fin 8) :
    (rowOf R i).get c = (R i c).val := by
  fin_cases c <;> rfl

private def compatRow (ri rj : R8 ℕ) (c1 r1 rjc1 : ℕ) : ℕ :=
  if Nat.ble r1 rjc1 then
    let b0 := if Nat.beq 0 c1 then 0 else if (Nat.ble rj.v0 ri.v0 && Nat.ble ri.v0 r1) || Nat.ble rjc1 rj.v0 then 0 else 1
    let b1 := if Nat.beq 1 c1 then 0 else if (Nat.ble rj.v1 ri.v1 && Nat.ble ri.v1 r1) || Nat.ble rjc1 rj.v1 then 0 else 2
    let b2 := if Nat.beq 2 c1 then 0 else if (Nat.ble rj.v2 ri.v2 && Nat.ble ri.v2 r1) || Nat.ble rjc1 rj.v2 then 0 else 4
    let b3 := if Nat.beq 3 c1 then 0 else if (Nat.ble rj.v3 ri.v3 && Nat.ble ri.v3 r1) || Nat.ble rjc1 rj.v3 then 0 else 8
    let b4 := if Nat.beq 4 c1 then 0 else if (Nat.ble rj.v4 ri.v4 && Nat.ble ri.v4 r1) || Nat.ble rjc1 rj.v4 then 0 else 16
    let b5 := if Nat.beq 5 c1 then 0 else if (Nat.ble rj.v5 ri.v5 && Nat.ble ri.v5 r1) || Nat.ble rjc1 rj.v5 then 0 else 32
    let b6 := if Nat.beq 6 c1 then 0 else if (Nat.ble rj.v6 ri.v6 && Nat.ble ri.v6 r1) || Nat.ble rjc1 rj.v6 then 0 else 64
    let b7 := if Nat.beq 7 c1 then 0 else if (Nat.ble rj.v7 ri.v7 && Nat.ble ri.v7 r1) || Nat.ble rjc1 rj.v7 then 0 else 128
    b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7
  else
    let b0 := if Nat.beq 0 c1 then 0 else if Nat.ble rj.v0 ri.v0 && Nat.ble ri.v0 r1 then 0 else 1
    let b1 := if Nat.beq 1 c1 then 0 else if Nat.ble rj.v1 ri.v1 && Nat.ble ri.v1 r1 then 0 else 2
    let b2 := if Nat.beq 2 c1 then 0 else if Nat.ble rj.v2 ri.v2 && Nat.ble ri.v2 r1 then 0 else 4
    let b3 := if Nat.beq 3 c1 then 0 else if Nat.ble rj.v3 ri.v3 && Nat.ble ri.v3 r1 then 0 else 8
    let b4 := if Nat.beq 4 c1 then 0 else if Nat.ble rj.v4 ri.v4 && Nat.ble ri.v4 r1 then 0 else 16
    let b5 := if Nat.beq 5 c1 then 0 else if Nat.ble rj.v5 ri.v5 && Nat.ble ri.v5 r1 then 0 else 32
    let b6 := if Nat.beq 6 c1 then 0 else if Nat.ble rj.v6 ri.v6 && Nat.ble ri.v6 r1 then 0 else 64
    let b7 := if Nat.beq 7 c1 then 0 else if Nat.ble rj.v7 ri.v7 && Nat.ble ri.v7 r1 then 0 else 128
    b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7

private def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℕ :=
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 +
  b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 +
  b7 * 72057594037927936

private def mkP0 (r0 r1 r2 r3 r4 r5 r6 r7 : R8 ℕ) : R8 ℕ :=
  let f (c1 a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : ℕ :=
    pack8 255 (compatRow r0 r1 c1 a0 a1) (compatRow r0 r2 c1 a0 a2)
      (compatRow r0 r3 c1 a0 a3) (compatRow r0 r4 c1 a0 a4)
      (compatRow r0 r5 c1 a0 a5) (compatRow r0 r6 c1 a0 a6) (compatRow r0 r7 c1 a0 a7)
  ⟨f 0 r0.v0 r1.v0 r2.v0 r3.v0 r4.v0 r5.v0 r6.v0 r7.v0,
   f 1 r0.v1 r1.v1 r2.v1 r3.v1 r4.v1 r5.v1 r6.v1 r7.v1,
   f 2 r0.v2 r1.v2 r2.v2 r3.v2 r4.v2 r5.v2 r6.v2 r7.v2,
   f 3 r0.v3 r1.v3 r2.v3 r3.v3 r4.v3 r5.v3 r6.v3 r7.v3,
   f 4 r0.v4 r1.v4 r2.v4 r3.v4 r4.v4 r5.v4 r6.v4 r7.v4,
   f 5 r0.v5 r1.v5 r2.v5 r3.v5 r4.v5 r5.v5 r6.v5 r7.v5,
   f 6 r0.v6 r1.v6 r2.v6 r3.v6 r4.v6 r5.v6 r6.v6 r7.v6,
   f 7 r0.v7 r1.v7 r2.v7 r3.v7 r4.v7 r5.v7 r6.v7 r7.v7⟩

private def mkP1 (r1 r2 r3 r4 r5 r6 r7 : R8 ℕ) : R8 ℕ :=
  let f (c1 a1 a2 a3 a4 a5 a6 a7 : ℕ) : ℕ :=
    pack8 255 255 (compatRow r1 r2 c1 a1 a2) (compatRow r1 r3 c1 a1 a3)
      (compatRow r1 r4 c1 a1 a4) (compatRow r1 r5 c1 a1 a5)
      (compatRow r1 r6 c1 a1 a6) (compatRow r1 r7 c1 a1 a7)
  ⟨f 0 r1.v0 r2.v0 r3.v0 r4.v0 r5.v0 r6.v0 r7.v0,
   f 1 r1.v1 r2.v1 r3.v1 r4.v1 r5.v1 r6.v1 r7.v1,
   f 2 r1.v2 r2.v2 r3.v2 r4.v2 r5.v2 r6.v2 r7.v2,
   f 3 r1.v3 r2.v3 r3.v3 r4.v3 r5.v3 r6.v3 r7.v3,
   f 4 r1.v4 r2.v4 r3.v4 r4.v4 r5.v4 r6.v4 r7.v4,
   f 5 r1.v5 r2.v5 r3.v5 r4.v5 r5.v5 r6.v5 r7.v5,
   f 6 r1.v6 r2.v6 r3.v6 r4.v6 r5.v6 r6.v6 r7.v6,
   f 7 r1.v7 r2.v7 r3.v7 r4.v7 r5.v7 r6.v7 r7.v7⟩

private def mkP2 (r2 r3 r4 r5 r6 r7 : R8 ℕ) : R8 ℕ :=
  let f (c1 a2 a3 a4 a5 a6 a7 : ℕ) : ℕ :=
    pack8 255 255 255 (compatRow r2 r3 c1 a2 a3) (compatRow r2 r4 c1 a2 a4)
      (compatRow r2 r5 c1 a2 a5) (compatRow r2 r6 c1 a2 a6) (compatRow r2 r7 c1 a2 a7)
  ⟨f 0 r2.v0 r3.v0 r4.v0 r5.v0 r6.v0 r7.v0,
   f 1 r2.v1 r3.v1 r4.v1 r5.v1 r6.v1 r7.v1,
   f 2 r2.v2 r3.v2 r4.v2 r5.v2 r6.v2 r7.v2,
   f 3 r2.v3 r3.v3 r4.v3 r5.v3 r6.v3 r7.v3,
   f 4 r2.v4 r3.v4 r4.v4 r5.v4 r6.v4 r7.v4,
   f 5 r2.v5 r3.v5 r4.v5 r5.v5 r6.v5 r7.v5,
   f 6 r2.v6 r3.v6 r4.v6 r5.v6 r6.v6 r7.v6,
   f 7 r2.v7 r3.v7 r4.v7 r5.v7 r6.v7 r7.v7⟩

private def mkP3 (r3 r4 r5 r6 r7 : R8 ℕ) : R8 ℕ :=
  let f (c1 a3 a4 a5 a6 a7 : ℕ) : ℕ :=
    pack8 255 255 255 255 (compatRow r3 r4 c1 a3 a4)
      (compatRow r3 r5 c1 a3 a5) (compatRow r3 r6 c1 a3 a6) (compatRow r3 r7 c1 a3 a7)
  ⟨f 0 r3.v0 r4.v0 r5.v0 r6.v0 r7.v0,
   f 1 r3.v1 r4.v1 r5.v1 r6.v1 r7.v1,
   f 2 r3.v2 r4.v2 r5.v2 r6.v2 r7.v2,
   f 3 r3.v3 r4.v3 r5.v3 r6.v3 r7.v3,
   f 4 r3.v4 r4.v4 r5.v4 r6.v4 r7.v4,
   f 5 r3.v5 r4.v5 r5.v5 r6.v5 r7.v5,
   f 6 r3.v6 r4.v6 r5.v6 r6.v6 r7.v6,
   f 7 r3.v7 r4.v7 r5.v7 r6.v7 r7.v7⟩

private def mkP4 (r4 r5 r6 r7 : R8 ℕ) : R8 ℕ :=
  let f (c1 a4 a5 a6 a7 : ℕ) : ℕ :=
    pack8 255 255 255 255 255
      (compatRow r4 r5 c1 a4 a5) (compatRow r4 r6 c1 a4 a6) (compatRow r4 r7 c1 a4 a7)
  ⟨f 0 r4.v0 r5.v0 r6.v0 r7.v0,
   f 1 r4.v1 r5.v1 r6.v1 r7.v1,
   f 2 r4.v2 r5.v2 r6.v2 r7.v2,
   f 3 r4.v3 r5.v3 r6.v3 r7.v3,
   f 4 r4.v4 r5.v4 r6.v4 r7.v4,
   f 5 r4.v5 r5.v5 r6.v5 r7.v5,
   f 6 r4.v6 r5.v6 r6.v6 r7.v6,
   f 7 r4.v7 r5.v7 r6.v7 r7.v7⟩

private def mkP5 (r5 r6 r7 : R8 ℕ) : R8 ℕ :=
  let f (c1 a5 a6 a7 : ℕ) : ℕ :=
    compatRow r5 r6 c1 a5 a6 + compatRow r5 r7 c1 a5 a7 * 256
  ⟨f 0 r5.v0 r6.v0 r7.v0,
   f 1 r5.v1 r6.v1 r7.v1,
   f 2 r5.v2 r6.v2 r7.v2,
   f 3 r5.v3 r6.v3 r7.v3,
   f 4 r5.v4 r6.v4 r7.v4,
   f 5 r5.v5 r6.v5 r7.v5,
   f 6 r5.v6 r6.v6 r7.v6,
   f 7 r5.v7 r6.v7 r7.v7⟩

private def allNonZero8 (x : ℕ) : Bool :=
  let y := (x &&& 0x7F7F7F7F7F7F7F7F) + 0x7F7F7F7F7F7F7F7F
  Nat.beq ((y ||| x) &&& 0x8080808080808080) 0x8080808080808080

private def pop8 (m : ℕ) : ℕ :=
  let m1 := (m &&& 0x55) + ((m >>> 1) &&& 0x55)
  let m2 := (m1 &&& 0x33) + ((m1 >>> 2) &&& 0x33)
  (m2 &&& 0x0F) + (m2 >>> 4)

private def leaf6 (a67 : ℕ) : ℕ :=
  let a6 := a67 &&& 255
  if Nat.beq a6 0 then 0 else
  let a7 := a67 >>> 8
  if Nat.beq a7 0 then 0 else
  pop8 a6 * pop8 a7 - pop8 (a6 &&& a7)

private def dfs5 (p5 : R8 ℕ) (avail : ℕ) : ℕ :=
  let m := (avail >>> 40) &&& 255
  let a67 := avail >>> 48
  (if Nat.beq (m &&& 15) 0 then 0 else
    (if Nat.beq (m &&& 1) 0 then 0 else leaf6 (a67 &&& p5.v0)) +
    (if Nat.beq (m &&& 2) 0 then 0 else leaf6 (a67 &&& p5.v1)) +
    (if Nat.beq (m &&& 4) 0 then 0 else leaf6 (a67 &&& p5.v2)) +
    (if Nat.beq (m &&& 8) 0 then 0 else leaf6 (a67 &&& p5.v3))) +
  (if Nat.beq (m &&& 240) 0 then 0 else
    (if Nat.beq (m &&& 16) 0 then 0 else leaf6 (a67 &&& p5.v4)) +
    (if Nat.beq (m &&& 32) 0 then 0 else leaf6 (a67 &&& p5.v5)) +
    (if Nat.beq (m &&& 64) 0 then 0 else leaf6 (a67 &&& p5.v6)) +
    (if Nat.beq (m &&& 128) 0 then 0 else leaf6 (a67 &&& p5.v7)))

private def step4 (p5 : R8 ℕ) (avail mask : ℕ) : ℕ :=
  let na := avail &&& mask
  if allNonZero8 na then dfs5 p5 na else 0

private def dfs4 (p4 p5 : R8 ℕ) (avail : ℕ) : ℕ :=
  let m := (avail >>> 32) &&& 255
  (if Nat.beq (m &&& 15) 0 then 0 else
    (if Nat.beq (m &&& 1) 0 then 0 else step4 p5 avail p4.v0) +
    (if Nat.beq (m &&& 2) 0 then 0 else step4 p5 avail p4.v1) +
    (if Nat.beq (m &&& 4) 0 then 0 else step4 p5 avail p4.v2) +
    (if Nat.beq (m &&& 8) 0 then 0 else step4 p5 avail p4.v3)) +
  (if Nat.beq (m &&& 240) 0 then 0 else
    (if Nat.beq (m &&& 16) 0 then 0 else step4 p5 avail p4.v4) +
    (if Nat.beq (m &&& 32) 0 then 0 else step4 p5 avail p4.v5) +
    (if Nat.beq (m &&& 64) 0 then 0 else step4 p5 avail p4.v6) +
    (if Nat.beq (m &&& 128) 0 then 0 else step4 p5 avail p4.v7))

private def step3 (p4 p5 : R8 ℕ) (avail mask : ℕ) : ℕ :=
  let na := avail &&& mask
  if allNonZero8 na then dfs4 p4 p5 na else 0

private def dfs3 (p3 p4 p5 : R8 ℕ) (avail : ℕ) : ℕ :=
  let m := (avail >>> 24) &&& 255
  (if Nat.beq (m &&& 15) 0 then 0 else
    (if Nat.beq (m &&& 1) 0 then 0 else step3 p4 p5 avail p3.v0) +
    (if Nat.beq (m &&& 2) 0 then 0 else step3 p4 p5 avail p3.v1) +
    (if Nat.beq (m &&& 4) 0 then 0 else step3 p4 p5 avail p3.v2) +
    (if Nat.beq (m &&& 8) 0 then 0 else step3 p4 p5 avail p3.v3)) +
  (if Nat.beq (m &&& 240) 0 then 0 else
    (if Nat.beq (m &&& 16) 0 then 0 else step3 p4 p5 avail p3.v4) +
    (if Nat.beq (m &&& 32) 0 then 0 else step3 p4 p5 avail p3.v5) +
    (if Nat.beq (m &&& 64) 0 then 0 else step3 p4 p5 avail p3.v6) +
    (if Nat.beq (m &&& 128) 0 then 0 else step3 p4 p5 avail p3.v7))

private def step2 (p3 p4 p5 : R8 ℕ) (avail mask : ℕ) : ℕ :=
  let na := avail &&& mask
  if allNonZero8 na then dfs3 p3 p4 p5 na else 0

private def dfs2 (p2 p3 p4 p5 : R8 ℕ) (avail : ℕ) : ℕ :=
  let m := (avail >>> 16) &&& 255
  (if Nat.beq (m &&& 15) 0 then 0 else
    (if Nat.beq (m &&& 1) 0 then 0 else step2 p3 p4 p5 avail p2.v0) +
    (if Nat.beq (m &&& 2) 0 then 0 else step2 p3 p4 p5 avail p2.v1) +
    (if Nat.beq (m &&& 4) 0 then 0 else step2 p3 p4 p5 avail p2.v2) +
    (if Nat.beq (m &&& 8) 0 then 0 else step2 p3 p4 p5 avail p2.v3)) +
  (if Nat.beq (m &&& 240) 0 then 0 else
    (if Nat.beq (m &&& 16) 0 then 0 else step2 p3 p4 p5 avail p2.v4) +
    (if Nat.beq (m &&& 32) 0 then 0 else step2 p3 p4 p5 avail p2.v5) +
    (if Nat.beq (m &&& 64) 0 then 0 else step2 p3 p4 p5 avail p2.v6) +
    (if Nat.beq (m &&& 128) 0 then 0 else step2 p3 p4 p5 avail p2.v7))

private def step1 (p2 p3 p4 p5 : R8 ℕ) (avail mask : ℕ) : ℕ :=
  let na := avail &&& mask
  if allNonZero8 na then dfs2 p2 p3 p4 p5 na else 0

private def dfs1 (p1 p2 p3 p4 p5 : R8 ℕ) (avail : ℕ) : ℕ :=
  let m := (avail >>> 8) &&& 255
  (if Nat.beq (m &&& 15) 0 then 0 else
    (if Nat.beq (m &&& 1) 0 then 0 else step1 p2 p3 p4 p5 avail p1.v0) +
    (if Nat.beq (m &&& 2) 0 then 0 else step1 p2 p3 p4 p5 avail p1.v1) +
    (if Nat.beq (m &&& 4) 0 then 0 else step1 p2 p3 p4 p5 avail p1.v2) +
    (if Nat.beq (m &&& 8) 0 then 0 else step1 p2 p3 p4 p5 avail p1.v3)) +
  (if Nat.beq (m &&& 240) 0 then 0 else
    (if Nat.beq (m &&& 16) 0 then 0 else step1 p2 p3 p4 p5 avail p1.v4) +
    (if Nat.beq (m &&& 32) 0 then 0 else step1 p2 p3 p4 p5 avail p1.v5) +
    (if Nat.beq (m &&& 64) 0 then 0 else step1 p2 p3 p4 p5 avail p1.v6) +
    (if Nat.beq (m &&& 128) 0 then 0 else step1 p2 p3 p4 p5 avail p1.v7))

private def countRows (r0 r1 r2 r3 r4 r5 r6 r7 : R8 ℕ) : ℕ :=
  let p0 := mkP0 r0 r1 r2 r3 r4 r5 r6 r7
  let p1 := mkP1 r1 r2 r3 r4 r5 r6 r7
  let p2 := mkP2 r2 r3 r4 r5 r6 r7
  let p3 := mkP3 r3 r4 r5 r6 r7
  let p4 := mkP4 r4 r5 r6 r7
  let p5 := mkP5 r5 r6 r7
  dfs1 p1 p2 p3 p4 p5 p0.v0 + dfs1 p1 p2 p3 p4 p5 p0.v1 +
  dfs1 p1 p2 p3 p4 p5 p0.v2 + dfs1 p1 p2 p3 p4 p5 p0.v3 +
  dfs1 p1 p2 p3 p4 p5 p0.v4 + dfs1 p1 p2 p3 p4 p5 p0.v5 +
  dfs1 p1 p2 p3 p4 p5 p0.v6 + dfs1 p1 p2 p3 p4 p5 p0.v7

-- Clean soundness helpers
private lemma ble_eq_false_iff (a b : ℕ) : Nat.ble a b = false ↔ b < a := by
  have h := @Nat.ble_eq a b
  cases hb : Nat.ble a b <;> simp_all <;> omega

private lemma beq_eq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  have h := @Nat.beq_eq a b
  cases hb : Nat.beq a b <;> simp_all

private lemma ite_nested_bool (a b : Bool) (p : ℕ) :
    (if a = true then 0 else if b = true then 0 else p) = if (a || b) = true then 0 else p := by
  cases a <;> cases b <;> rfl

private lemma compatRow_lt (ri rj : R8 ℕ) (c1 r1 rjc1 : ℕ) :
    compatRow ri rj c1 r1 rjc1 < 256 := by
  have hle : ∀ (b : Bool) (p : ℕ), (if b = true then 0 else p) ≤ p := fun b p => by cases b <;> simp
  unfold compatRow
  have hle8 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      (if b0 = true then 0 else 1) + (if b1 = true then 0 else 2) +
      (if b2 = true then 0 else 4) + (if b3 = true then 0 else 8) +
      (if b4 = true then 0 else 16) + (if b5 = true then 0 else 32) +
      (if b6 = true then 0 else 64) + (if b7 = true then 0 else 128) < 256 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    have := hle b0 1; have := hle b1 2; have := hle b2 4; have := hle b3 8
    have := hle b4 16; have := hle b5 32; have := hle b6 64; have := hle b7 128; omega
  cases Nat.ble r1 rjc1 <;> simp only [Bool.false_eq_true, ↓reduceIte, ite_nested_bool] <;> exact hle8 _ _ _ _ _ _ _ _

private lemma testBit_sum8_bool (c0 c1 c2 c3 c4 c5 c6 c7 : Bool) (k : Fin 8) :
    ((if c0 then 0 else 1) + (if c1 then 0 else 2) + (if c2 then 0 else 4) +
     (if c3 then 0 else 8) + (if c4 then 0 else 16) + (if c5 then 0 else 32) +
     (if c6 then 0 else 64) + (if c7 then 0 else 128)).testBit k.val =
    match k.val with
    | 0 => !c0 | 1 => !c1 | 2 => !c2 | 3 => !c3
    | 4 => !c4 | 5 => !c5 | 6 => !c6 | _ => !c7 := by
  decide +revert

private lemma testBit_compatRow (R : Fin 8 → Fin 8 → Fin 8)
    (hRow : ∀ i, Function.Bijective (R i))
    (hCol : ∀ j, Function.Bijective (fun i => R i j))
    (i j c1 c2 : Fin 8) (hij : i ≠ j) (hc : c1 ≠ c2)
    (h1 : ¬ (R j c2 < R i c2 ∧ R i c2 < R i c1))
    (h2 : ¬ (R i c1 < R j c1 ∧ R j c1 < R j c2)) :
    (compatRow (rowOf R i) (rowOf R j) c1.val (R i c1).val (R j c1).val).testBit c2.val = true := by
  have hne1 : (R j c2).val ≠ (R i c2).val := fun h => hij ((hCol c2).1 (Fin.ext h)).symm
  have hne2 : (R i c2).val ≠ (R i c1).val := fun h => hc ((hRow i).1 (Fin.ext h)).symm
  have hne3 : (R i c1).val ≠ (R j c1).val := fun h => hij ((hCol c1).1 (Fin.ext h))
  have hne4 : (R j c1).val ≠ (R j c2).val := fun h => hc ((hRow j).1 (Fin.ext h))
  have h1' : ¬ ((R j c2).val < (R i c2).val ∧ (R i c2).val < (R i c1).val) := h1
  have h2' : ¬ ((R i c1).val < (R j c1).val ∧ (R j c1).val < (R j c2).val) := h2
  have hc' : c2.val ≠ c1.val := fun h => hc (Fin.ext h.symm)
  unfold compatRow rowOf
  have hc2 : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 ∨ c2 = 4 ∨ c2 = 5 ∨ c2 = 6 ∨ c2 = 7 := by
    fin_cases c2 <;> simp
  have hv2 : (2 : Fin 8).val = 2 := rfl
  have hv3 : (3 : Fin 8).val = 3 := rfl
  have hv4 : (4 : Fin 8).val = 4 := rfl
  have hv5 : (5 : Fin 8).val = 5 := rfl
  have hv6 : (6 : Fin 8).val = 6 := rfl
  have hv7 : (7 : Fin 8).val = 7 := rfl
  by_cases hle : Nat.ble (R i c1).val (R j c1).val = true
  · have hle' : (R i c1).val ≤ (R j c1).val := Nat.ble_eq.mp hle
    simp only [hle, ↓reduceIte, ite_nested_bool, testBit_sum8_bool]
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        beq_eq_false_iff, ble_eq_false_iff, Fin.val_zero, Fin.val_one, hv2, hv3, hv4, hv5, hv6, hv7] at hne1 hne2 hne3 hne4 h1' h2' hc' ⊢) <;> omega
  · simp only [hle, Bool.false_eq_true, ↓reduceIte, ite_nested_bool, testBit_sum8_bool]
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        beq_eq_false_iff, ble_eq_false_iff, Fin.val_zero, Fin.val_one, hv2, hv3, hv4, hv5, hv6, hv7] at hne1 hne2 hne3 hne4 h1' h2' hc' ⊢) <;> omega

private lemma testBit_add_256 (a b : ℕ) (ha : a < 256) (k : ℕ) :
    (a + b * 256).testBit k = if k < 8 then a.testBit k else b.testBit (k - 8) := by
  by_cases hk : k < 8
  · simp only [hk, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    interval_cases k <;> omega
  · simp only [hk, ↓reduceIte]
    have h256 : (256 : ℕ) = 2 ^ 8 := by decide
    rw [h256, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ 8 * 2 ^ (k - 8) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (a + b * 2 ^ 8) / 2 ^ 8 = b := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv]

private lemma pack8_lt (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 64 := by
  unfold pack8; omega

private lemma testBit_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256)
    (j c : Fin 8) :
    (pack8 b0 b1 b2 b3 b4 b5 b6 b7).testBit (8 * j.val + c.val) =
    (match j.val with
     | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
     | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7).testBit c.val := by
  have hnest : pack8 b0 b1 b2 b3 b4 b5 b6 b7 =
      b0 + (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256) * 256) * 256 := by
    unfold pack8; ring
  rw [hnest]
  fin_cases j <;> simp only [Fin.val_mk]
  · rw [testBit_add_256 _ _ h0]; simp [c.isLt]
  · rw [testBit_add_256 _ _ h0]; simp only [show ¬ 8 * 1 + c.val < 8 by omega, ↓reduceIte, show 8 * 1 + c.val - 8 = c.val by omega]
    rw [testBit_add_256 _ _ h1]; simp [c.isLt]
  · rw [testBit_add_256 _ _ h0]; simp only [show ¬ 8 * 2 + c.val < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h1]; simp only [show ¬ 8 * 2 + c.val - 8 < 8 by omega, ↓reduceIte, show 8 * 2 + c.val - 8 - 8 = c.val by omega]
    rw [testBit_add_256 _ _ h2]; simp [c.isLt]
  · rw [testBit_add_256 _ _ h0]; simp only [show ¬ 8 * 3 + c.val < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h1]; simp only [show ¬ 8 * 3 + c.val - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h2]; simp only [show ¬ 8 * 3 + c.val - 8 - 8 < 8 by omega, ↓reduceIte, show 8 * 3 + c.val - 8 - 8 - 8 = c.val by omega]
    rw [testBit_add_256 _ _ h3]; simp [c.isLt]
  · rw [testBit_add_256 _ _ h0]; simp only [show ¬ 8 * 4 + c.val < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h1]; simp only [show ¬ 8 * 4 + c.val - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h2]; simp only [show ¬ 8 * 4 + c.val - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h3]; simp only [show ¬ 8 * 4 + c.val - 8 - 8 - 8 < 8 by omega, ↓reduceIte, show 8 * 4 + c.val - 8 - 8 - 8 - 8 = c.val by omega]
    rw [testBit_add_256 _ _ h4]; simp [c.isLt]
  · rw [testBit_add_256 _ _ h0]; simp only [show ¬ 8 * 5 + c.val < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h1]; simp only [show ¬ 8 * 5 + c.val - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h2]; simp only [show ¬ 8 * 5 + c.val - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h3]; simp only [show ¬ 8 * 5 + c.val - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h4]; simp only [show ¬ 8 * 5 + c.val - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte, show 8 * 5 + c.val - 8 - 8 - 8 - 8 - 8 = c.val by omega]
    rw [testBit_add_256 _ _ h5]; simp [c.isLt]
  · rw [testBit_add_256 _ _ h0]; simp only [show ¬ 8 * 6 + c.val < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h1]; simp only [show ¬ 8 * 6 + c.val - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h2]; simp only [show ¬ 8 * 6 + c.val - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h3]; simp only [show ¬ 8 * 6 + c.val - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h4]; simp only [show ¬ 8 * 6 + c.val - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h5]; simp only [show ¬ 8 * 6 + c.val - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte, show 8 * 6 + c.val - 8 - 8 - 8 - 8 - 8 - 8 = c.val by omega]
    rw [testBit_add_256 _ _ h6]; simp [c.isLt]
  · rw [testBit_add_256 _ _ h0]; simp only [show ¬ 8 * 7 + c.val < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h1]; simp only [show ¬ 8 * 7 + c.val - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h2]; simp only [show ¬ 8 * 7 + c.val - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h3]; simp only [show ¬ 8 * 7 + c.val - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h4]; simp only [show ¬ 8 * 7 + c.val - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h5]; simp only [show ¬ 8 * 7 + c.val - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ h6]; simp only [show ¬ 8 * 7 + c.val - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte, show 8 * 7 + c.val - 8 - 8 - 8 - 8 - 8 - 8 - 8 = c.val by omega]

private lemma allNonZero8_of_bytes (x : ℕ)
    (hx : ∀ j : Fin 8, ((x >>> (8 * j.val)) &&& 255) ≠ 0) :
    allNonZero8 x = true := by
  have hbyte : ∀ b : Fin 256, b.val ≠ 0 → (((b.val &&& 0x7F) + 0x7F) ||| b.val) &&& 0x80 = 0x80 := by
    intro b hb
    have h16 : ∀ a c : Fin 16, a.val * 16 + c.val ≠ 0 →
        ((((a.val * 16 + c.val) &&& 0x7F) + 0x7F) ||| (a.val * 16 + c.val)) &&& 0x80 = 0x80 := by decide
    have := h16 ⟨b.val / 16, by omega⟩ ⟨b.val % 16, by omega⟩ (by simp; omega)
    simpa [Nat.div_add_mod'] using this
  have hlow : ∀ (y : ℕ) (j : Fin 8),
      ((y &&& 0x7F7F7F7F7F7F7F7F) + 0x7F7F7F7F7F7F7F7F).testBit (8 * j.val + 7) =
      (((y >>> (8 * j.val)) &&& 0x7F) + 0x7F).testBit 7 := by
    intro y j
    have hlt128 : ∀ m : ℕ, (y >>> m) &&& 0x7F < 128 := fun m => by
      have := Nat.and_le_right (n := y >>> m) (m := 0x7F); omega
    have hpack_y : y &&& 0x7F7F7F7F7F7F7F7F =
        pack8 ((y >>> 0) &&& 0x7F) ((y >>> 8) &&& 0x7F) ((y >>> 16) &&& 0x7F) ((y >>> 24) &&& 0x7F)
              ((y >>> 32) &&& 0x7F) ((y >>> 40) &&& 0x7F) ((y >>> 48) &&& 0x7F) ((y >>> 56) &&& 0x7F) := by
      apply Nat.eq_of_testBit_eq; intro t
      by_cases ht : t < 64
      · have h7f_bit : ∀ (j0 c0 : Fin 8),
            (0x7F7F7F7F7F7F7F7F : ℕ).testBit (8 * j0.val + c0.val) = (0x7F : ℕ).testBit c0.val := by decide
        let j' : Fin 8 := ⟨t / 8, by omega⟩
        let c' : Fin 8 := ⟨t % 8, by omega⟩
        have ht8 : t = 8 * j'.val + c'.val := by simp [j', c']; omega
        rw [ht8, testBit_pack8 _ _ _ _ _ _ _ _
          (by have := hlt128 0; omega) (by have := hlt128 8; omega) (by have := hlt128 16; omega) (by have := hlt128 24; omega)
          (by have := hlt128 32; omega) (by have := hlt128 40; omega) (by have := hlt128 48; omega) (by have := hlt128 56; omega) j' c']
        rw [Nat.testBit_and, h7f_bit j' c']
        have hcase : ∀ (j0 c0 : Fin 8),
            (match j0.val with
             | 0 => (y >>> 0) &&& 0x7F | 1 => (y >>> 8) &&& 0x7F | 2 => (y >>> 16) &&& 0x7F | 3 => (y >>> 24) &&& 0x7F
             | 4 => (y >>> 32) &&& 0x7F | 5 => (y >>> 40) &&& 0x7F | 6 => (y >>> 48) &&& 0x7F | _ => (y >>> 56) &&& 0x7F).testBit c0.val =
            (y.testBit (8 * j0.val + c0.val) && (0x7F : ℕ).testBit c0.val) := by
          intro j0 c0; fin_cases j0 <;> simp [Nat.testBit_and, Nat.testBit_shiftRight]
        exact (hcase j' c').symm
      · have hp : 2 ^ 64 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : (y &&& 0x7F7F7F7F7F7F7F7F).testBit t = false := by
          rw [Nat.testBit_and, Nat.testBit_lt_two_pow (x := 0x7F7F7F7F7F7F7F7F) (by omega), Bool.and_false]
        have h2 : (pack8 ((y >>> 0) &&& 0x7F) ((y >>> 8) &&& 0x7F) ((y >>> 16) &&& 0x7F) ((y >>> 24) &&& 0x7F)
              ((y >>> 32) &&& 0x7F) ((y >>> 40) &&& 0x7F) ((y >>> 48) &&& 0x7F) ((y >>> 56) &&& 0x7F)).testBit t = false := by
          apply Nat.testBit_lt_two_pow
          have := pack8_lt ((y >>> 0) &&& 0x7F) ((y >>> 8) &&& 0x7F) ((y >>> 16) &&& 0x7F) ((y >>> 24) &&& 0x7F)
            ((y >>> 32) &&& 0x7F) ((y >>> 40) &&& 0x7F) ((y >>> 48) &&& 0x7F) ((y >>> 56) &&& 0x7F)
            (by have := hlt128 0; omega) (by have := hlt128 8; omega) (by have := hlt128 16; omega) (by have := hlt128 24; omega)
            (by have := hlt128 32; omega) (by have := hlt128 40; omega) (by have := hlt128 48; omega) (by have := hlt128 56; omega)
          omega
        rw [h1, h2]
    have h7f : (0x7F7F7F7F7F7F7F7F : ℕ) = pack8 0x7F 0x7F 0x7F 0x7F 0x7F 0x7F 0x7F 0x7F := by decide
    have hpack_add : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ,
        pack8 a0 a1 a2 a3 a4 a5 a6 a7 + pack8 b0 b1 b2 b3 b4 b5 b6 b7 =
        pack8 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) := by
      intros; unfold pack8; ring
    rw [hpack_y, h7f, hpack_add]
    have htb := testBit_pack8
      (((y >>> 0) &&& 0x7F) + 0x7F) (((y >>> 8) &&& 0x7F) + 0x7F) (((y >>> 16) &&& 0x7F) + 0x7F) (((y >>> 24) &&& 0x7F) + 0x7F)
      (((y >>> 32) &&& 0x7F) + 0x7F) (((y >>> 40) &&& 0x7F) + 0x7F) (((y >>> 48) &&& 0x7F) + 0x7F) (((y >>> 56) &&& 0x7F) + 0x7F)
      (by have := hlt128 0; omega) (by have := hlt128 8; omega) (by have := hlt128 16; omega) (by have := hlt128 24; omega)
      (by have := hlt128 32; omega) (by have := hlt128 40; omega) (by have := hlt128 48; omega) (by have := hlt128 56; omega)
      j ⟨7, by omega⟩
    rw [htb]
    fin_cases j <;> rfl
  unfold allNonZero8
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : (0x8080808080808080 : ℕ).testBit i = false
  · simp [hi]
  · simp only [Bool.not_eq_false] at hi
    rw [hi, Bool.and_true]
    have hlt : i < 64 := by
      by_contra hge
      have : (0x8080808080808080 : ℕ) < 2 ^ i := by
        have : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega
      rw [Nat.testBit_lt_two_pow this] at hi; exact Bool.noConfusion hi
    have h80 : ∀ k : Fin 64, (0x8080808080808080 : ℕ).testBit k.val = true →
        k.val = 7 ∨ k.val = 15 ∨ k.val = 23 ∨ k.val = 31 ∨ k.val = 39 ∨ k.val = 47 ∨ k.val = 55 ∨ k.val = 63 := by decide
    have hi_cases := h80 ⟨i, hlt⟩ hi
    have hcheck : ∀ j : Fin 8,
        (((x &&& 0x7F7F7F7F7F7F7F7F) + 0x7F7F7F7F7F7F7F7F) ||| x).testBit (8 * j.val + 7) = true := by
      intro j
      rw [Nat.testBit_or, hlow x j]
      let b : Fin 256 := ⟨(x >>> (8 * j.val)) &&& 255, by have := Nat.and_le_right (n := x >>> (8 * j.val)) (m := 255); omega⟩
      have hb := hbyte b (hx j)
      have hb7 : (((b.val &&& 0x7F) + 0x7F) ||| b.val).testBit 7 = true := by
        have := congrArg (fun n => n.testBit 7) hb
        have h128 : (0x80 : ℕ).testBit 7 = true := by decide
        rw [Nat.testBit_and, h128, Bool.and_true] at this
        exact this
      rw [Nat.testBit_or] at hb7
      have h1 : (b.val &&& 0x7F) = (x >>> (8 * j.val)) &&& 0x7F := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [b, Nat.testBit_and]
        by_cases hk : k < 7
        · have h255 : (255 : ℕ).testBit k = true := by interval_cases k <;> decide
          simp [h255]
        · have : (0x7F : ℕ).testBit k = false := by
            apply Nat.testBit_lt_two_pow
            have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
          simp [this]
      have h2 : b.val.testBit 7 = x.testBit (8 * j.val + 7) := by
        have h255_7 : (255 : ℕ).testBit 7 = true := by decide
        simp [b, Nat.testBit_and, Nat.testBit_shiftRight, h255_7]
      rw [← h1, ← h2]; exact hb7
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcheck 0
    · exact hcheck 1
    · exact hcheck 2
    · exact hcheck 3
    · exact hcheck 4
    · exact hcheck 5
    · exact hcheck 6
    · exact hcheck 7

private lemma pop8_eq_card (m : ℕ) (hm : m < 256) :
    pop8 m = (Finset.univ.filter (fun c : Fin 8 => m.testBit c.val = true)).card := by
  have h16 : ∀ a b : Fin 16, pop8 (a.val * 16 + b.val) =
      (Finset.univ.filter (fun c : Fin 8 => (a.val * 16 + b.val).testBit c.val = true)).card := by decide
  have := h16 ⟨m / 16, by omega⟩ ⟨m % 16, by omega⟩
  simpa [Nat.div_add_mod'] using this

private lemma leaf6_bound (a67 : ℕ) (ha67 : a67 < 65536) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      a67.testBit p.1.val = true ∧ a67.testBit (8 + p.2.val) = true ∧ p.1 ≠ p.2)).card ≤ leaf6 a67 := by
  let a6 := a67 &&& 255
  let a7 := a67 >>> 8
  have ha6_lt : a6 < 256 := by have := Nat.and_le_right (n := a67) (m := 255); omega
  have ha7_lt : a7 < 256 := by dsimp [a7]; rw [Nat.shiftRight_eq_div_pow]; omega
  have ht6 : ∀ c : Fin 8, a6.testBit c.val = a67.testBit c.val := by
    intro c; simp only [a6, Nat.testBit_and]
    have : (255 : ℕ).testBit c.val = true := by revert c; decide
    rw [this, Bool.and_true]
  have ht7 : ∀ c : Fin 8, a7.testBit c.val = a67.testBit (8 + c.val) := by
    intro c; simp [a7, Nat.testBit_shiftRight]
  let S6 : Finset (Fin 8) := Finset.univ.filter (fun c : Fin 8 => a6.testBit c.val = true)
  let S7 : Finset (Fin 8) := Finset.univ.filter (fun c : Fin 8 => a7.testBit c.val = true)
  have hset : Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      a67.testBit p.1.val = true ∧ a67.testBit (8 + p.2.val) = true ∧ p.1 ≠ p.2) =
      (S6 ×ˢ S7).filter (fun p => p.1 ≠ p.2) := by
    ext ⟨c6, c7⟩; simp [S6, S7, ht6, ht7, and_assoc]
  rw [hset]; unfold leaf6
  change ((S6 ×ˢ S7).filter (fun p => p.1 ≠ p.2)).card ≤
    if Nat.beq a6 0 then 0 else if Nat.beq a7 0 then 0 else pop8 a6 * pop8 a7 - pop8 (a6 &&& a7)
  by_cases h6 : Nat.beq a6 0 = true
  · simp only [h6, ↓reduceIte]
    have hS6 : S6 = ∅ := by ext c; simp [S6, Nat.beq_eq.mp h6]
    simp [hS6]
  · simp only [h6, Bool.false_eq_true, ↓reduceIte]
    by_cases h7 : Nat.beq a7 0 = true
    · simp only [h7, ↓reduceIte]
      have hS7 : S7 = ∅ := by ext c; simp [S7, Nat.beq_eq.mp h7]
      simp [hS7]
    · simp only [h7, Bool.false_eq_true, ↓reduceIte]
      have hdiag : ((S6 ×ˢ S7).filter (fun p => p.1 = p.2)).card = (S6 ∩ S7).card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact Finset.mem_inter.mpr ⟨hp.1.1, hp.2 ▸ hp.1.2⟩
        · intro p1 hp1 p2 hp2 h; simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext h (hp1.2.symm.trans (h.trans hp2.2))
        · intro c hc; simp only [Finset.mem_inter] at hc
          exact ⟨(c, c), by simp [hc.1, hc.2], rfl⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := S6 ×ˢ S7) (p := fun p => p.1 = p.2)
      rw [hdiag, Finset.card_product] at hsplit
      have hcap : (S6 ∩ S7).card = pop8 (a6 &&& a7) := by
        rw [pop8_eq_card (a6 &&& a7) (by have := Nat.and_le_right (n := a6) (m := a7); omega)]
        congr 1; ext c; simp [S6, S7, Nat.testBit_and]
      rw [pop8_eq_card a6 ha6_lt, pop8_eq_card a7 ha7_lt, ← hcap]
      have hne_eq : ((S6 ×ˢ S7).filter (fun p => p.1 ≠ p.2)).card = ((S6 ×ˢ S7).filter (fun p => ¬ p.1 = p.2)).card := rfl
      rw [hne_eq]
      dsimp only [S6, S7] at hsplit ⊢; omega

private lemma sum_byte_bits (m : ℕ) (f : Fin 8 → ℕ) :
    (∑ c : Fin 8, if m.testBit c.val = true then f c else 0) =
    (if Nat.beq (m &&& 15) 0 then 0 else
      (if Nat.beq (m &&& 1) 0 then 0 else f 0) +
      (if Nat.beq (m &&& 2) 0 then 0 else f 1) +
      (if Nat.beq (m &&& 4) 0 then 0 else f 2) +
      (if Nat.beq (m &&& 8) 0 then 0 else f 3)) +
    (if Nat.beq (m &&& 240) 0 then 0 else
      (if Nat.beq (m &&& 16) 0 then 0 else f 4) +
      (if Nat.beq (m &&& 32) 0 then 0 else f 5) +
      (if Nat.beq (m &&& 64) 0 then 0 else f 6) +
      (if Nat.beq (m &&& 128) 0 then 0 else f 7)) := by
  have hbit : ∀ (n : ℕ) (k : Fin 8), n.testBit k.val = !Nat.beq (n &&& (2 ^ k.val)) 0 := by
    intro n k
    by_cases h : n.testBit k.val = true
    · have hnz : n &&& 2 ^ k.val ≠ 0 := by
        intro h0
        have := congrArg (fun x => x.testBit k.val) h0
        rw [Nat.testBit_and, Nat.testBit_two_pow_self, h, Bool.and_true, Nat.zero_testBit] at this
        exact Bool.noConfusion this
      rw [h, (beq_eq_false_iff _ _).mpr hnz]; rfl
    · have hf : n.testBit k.val = false := Bool.eq_false_iff.mpr h
      have hz : n &&& 2 ^ k.val = 0 := by
        apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases ht : k.val = t
        · subst ht; simp [hf]
        · simp [ht]
      rw [hf, hz]; rfl
  have hsub : ∀ mask p : ℕ, m &&& mask = 0 → mask &&& p = p → m &&& p = 0 := by
    intro mask p h0 hp
    rw [← hp, ← Nat.and_assoc, h0, Nat.zero_and]
  have hlow : Nat.beq (m &&& 15) 0 = true →
      Nat.beq (m &&& 1) 0 = true ∧ Nat.beq (m &&& 2) 0 = true ∧
      Nat.beq (m &&& 4) 0 = true ∧ Nat.beq (m &&& 8) 0 = true := by
    intro h; have h0 := Nat.beq_eq.mp h
    exact ⟨Nat.beq_eq.mpr (hsub 15 1 h0 rfl), Nat.beq_eq.mpr (hsub 15 2 h0 rfl),
           Nat.beq_eq.mpr (hsub 15 4 h0 rfl), Nat.beq_eq.mpr (hsub 15 8 h0 rfl)⟩
  have hhigh : Nat.beq (m &&& 240) 0 = true →
      Nat.beq (m &&& 16) 0 = true ∧ Nat.beq (m &&& 32) 0 = true ∧
      Nat.beq (m &&& 64) 0 = true ∧ Nat.beq (m &&& 128) 0 = true := by
    intro h; have h0 := Nat.beq_eq.mp h
    exact ⟨Nat.beq_eq.mpr (hsub 240 16 h0 rfl), Nat.beq_eq.mpr (hsub 240 32 h0 rfl),
           Nat.beq_eq.mpr (hsub 240 64 h0 rfl), Nat.beq_eq.mpr (hsub 240 128 h0 rfl)⟩
  have hb0 : m.testBit (0 : Fin 8).val = !Nat.beq (m &&& 1) 0 := hbit m 0
  have hb1 : m.testBit (1 : Fin 8).val = !Nat.beq (m &&& 2) 0 := hbit m 1
  have hb2 : m.testBit (2 : Fin 8).val = !Nat.beq (m &&& 4) 0 := hbit m 2
  have hb3 : m.testBit (3 : Fin 8).val = !Nat.beq (m &&& 8) 0 := hbit m 3
  have hb4 : m.testBit (4 : Fin 8).val = !Nat.beq (m &&& 16) 0 := hbit m 4
  have hb5 : m.testBit (5 : Fin 8).val = !Nat.beq (m &&& 32) 0 := hbit m 5
  have hb6 : m.testBit (6 : Fin 8).val = !Nat.beq (m &&& 64) 0 := hbit m 6
  have hb7 : m.testBit (7 : Fin 8).val = !Nat.beq (m &&& 128) 0 := hbit m 7
  have hiff : ∀ (b : Bool) (x : ℕ), (if (!b) = true then x else 0) = (if b = true then 0 else x) := fun b x => by cases b <;> rfl
  rw [Fin.sum_univ_eight, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  simp only [hiff]
  by_cases h1 : Nat.beq (m &&& 15) 0 = true <;> by_cases h2 : Nat.beq (m &&& 240) 0 = true
  · obtain ⟨a0, a1, a2, a3⟩ := hlow h1; obtain ⟨a4, a5, a6, a7⟩ := hhigh h2
    simp only [h1, h2, a0, a1, a2, a3, a4, a5, a6, a7, ↓reduceIte, Nat.add_zero]
  · obtain ⟨a0, a1, a2, a3⟩ := hlow h1
    simp only [h1, h2, a0, a1, a2, a3, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_assoc]
  · obtain ⟨a4, a5, a6, a7⟩ := hhigh h2
    simp only [h1, h2, a4, a5, a6, a7, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_assoc]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]

private noncomputable def cardValid (R : Fin 8 → Fin 8 → Fin 8) (k : ℕ) (avail : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin (8 - k) → Fin 8 =>
    (∀ a : Fin (8 - k), avail.testBit (8 * (k + a.val) + (f a).val) = true) ∧
    (∀ a b : Fin (8 - k), a ≠ b → f a ≠ f b) ∧
    (∀ a b : Fin (8 - k), a.val < b.val →
      let i : Fin 8 := ⟨k + a.val, by omega⟩
      let j : Fin 8 := ⟨k + b.val, by omega⟩
      ¬ (R j (f b) < R i (f b) ∧ R i (f b) < R i (f a)) ∧
      ¬ (R i (f a) < R j (f a) ∧ R j (f a) < R j (f b))))).card

private lemma cardValid6_le_leaf6 (R : Fin 8 → Fin 8 → Fin 8) (avail : ℕ) (hlt : avail < 2 ^ 64) :
    cardValid R 6 avail ≤ leaf6 (avail >>> 48) := by
  have ha67 : avail >>> 48 < 65536 := by rw [Nat.shiftRight_eq_div_pow]; omega
  calc cardValid R 6 avail
      ≤ (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
          (avail >>> 48).testBit p.1.val = true ∧ (avail >>> 48).testBit (8 + p.2.val) = true ∧ p.1 ≠ p.2)).card := by
        apply Finset.card_le_card_of_injOn (fun f => (f ⟨0, by omega⟩, f ⟨1, by omega⟩))
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          refine ⟨?_, ?_, hf.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; simp [Fin.ext_iff] at h)⟩
          · rw [Nat.testBit_shiftRight]
            simpa [show 48 + (f ⟨0, by omega⟩).val = 8 * (6 + 0) + (f ⟨0, by omega⟩).val by omega] using hf.1 ⟨0, by omega⟩
          · rw [Nat.testBit_shiftRight]
            have h1 := hf.1 ⟨1, by omega⟩
            rw [show 48 + (8 + (f ⟨1, by omega⟩).val) = 8 * (6 + 1) + (f ⟨1, by omega⟩).val by omega]
            exact h1
        · intro f1 _ f2 _ h
          simp only [Prod.mk.injEq] at h
          ext a
          have ha : a.val = 0 ∨ a.val = 1 := by omega
          rcases ha with ha | ha
          · have : a = ⟨0, by omega⟩ := Fin.ext ha; rw [this, h.1]
          · have : a = ⟨1, by omega⟩ := Fin.ext ha; rw [this, h.2]
    _ ≤ leaf6 (avail >>> 48) := leaf6_bound (avail >>> 48) ha67

private lemma testBit_255 (c : Fin 8) : (255 : ℕ).testBit c.val = true := by
  revert c; decide

private lemma cardValid_step (R : Fin 8 → Fin 8 → Fin 8)
    (hRow : ∀ i, Function.Bijective (R i))
    (hCol : ∀ j, Function.Bijective (fun i => R i j))
    (k : ℕ) (hk : k < 6) (avail : ℕ) (pk : R8 ℕ)
    (hpk : ∀ (c1 j c2 : Fin 8), k < j.val →
      (pk.get c1).testBit (8 * j.val + c2.val) =
      (compatRow (rowOf R ⟨k, by omega⟩) (rowOf R j) c1.val (R ⟨k, by omega⟩ c1).val (R j c1).val).testBit c2.val) :
    cardValid R k avail ≤
      ∑ c : Fin 8, if ((avail >>> (8 * k)) &&& 255).testBit c.val = true then
        cardValid R (k + 1) (avail &&& pk.get c) else 0 := by
  unfold cardValid
  have hpart : ∀ S : Finset (Fin (8 - k) → Fin 8),
      S.card = ∑ c : Fin 8, (S.filter (fun f => f ⟨0, by omega⟩ = c)).card := fun S => by
    have hbu : (Finset.univ.biUnion (fun c : Fin 8 => S.filter (fun f => f ⟨0, by omega⟩ = c))).card =
        ∑ c : Fin 8, (S.filter (fun f => f ⟨0, by omega⟩ = c)).card := by
      apply Finset.card_biUnion
      intro c1 _ c2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro f hf1 hf2
      simp only [Finset.mem_filter] at hf1 hf2; exact hne (hf1.2.symm.trans hf2.2)
    rw [← hbu]; congr 1; ext f; simp
  rw [hpart]; apply Finset.sum_le_sum; intro c _
  by_cases hc : ((avail >>> (8 * k)) &&& 255).testBit c.val = true
  · simp only [hc, ↓reduceIte]
    apply Finset.card_le_card_of_injOn (fun f => fun a : Fin (8 - (k + 1)) => f ⟨a.val + 1, by omega⟩)
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      obtain ⟨⟨h1, h2, h3⟩, hf0⟩ := hf
      refine ⟨?_, ?_, ?_⟩
      · intro a; rw [Nat.testBit_and]
        have ha1 : avail.testBit (8 * (k + 1 + a.val) + (f ⟨a.val + 1, by omega⟩).val) = true := by
          simpa [show k + (a.val + 1) = k + 1 + a.val by omega] using h1 ⟨a.val + 1, by omega⟩
        let j : Fin 8 := ⟨k + 1 + a.val, by omega⟩
        have ha2 : (pk.get c).testBit (8 * j.val + (f ⟨a.val + 1, by omega⟩).val) = true := by
          rw [hpk c j (f ⟨a.val + 1, by omega⟩) (by dsimp [j]; omega)]
          have hne_c : c ≠ f ⟨a.val + 1, by omega⟩ := by
            rw [← hf0]; exact h2 ⟨0, by omega⟩ ⟨a.val + 1, by omega⟩ (by intro h; simp [Fin.ext_iff] at h)
          have hcross := h3 ⟨0, by omega⟩ ⟨a.val + 1, by omega⟩ (by simp)
          simp only [Nat.add_zero, hf0] at hcross
          have hj_eq : (⟨k + (a.val + 1), by omega⟩ : Fin 8) = j := Fin.ext (by dsimp [j]; omega)
          rw [hj_eq] at hcross
          exact testBit_compatRow R hRow hCol ⟨k, by omega⟩ j c (f ⟨a.val + 1, by omega⟩)
            (by intro h; simp [j, Fin.ext_iff] at h; omega) hne_c hcross.1 hcross.2
        simp [j, ha1, ha2]
      · intro a b hab
        exact h2 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (by intro h; apply hab; apply Fin.ext; simp [Fin.ext_iff] at h; omega)
      · intro a b hab
        have ha := a.isLt; have hb := b.isLt
        have h := h3 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (by change a.val + 1 < b.val + 1; exact Nat.succ_lt_succ hab)
        have hi : (⟨k + (a.val + 1), by omega⟩ : Fin 8) = ⟨k + 1 + a.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hj : (⟨k + (b.val + 1), by omega⟩ : Fin 8) = ⟨k + 1 + b.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        simpa [hi, hj] using h
    · intro f1 hf1 f2 hf2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hf1 hf2
      ext a
      have ha_lt := a.isLt
      by_cases ha : a.val = 0
      · have : a = ⟨0, by omega⟩ := Fin.ext ha; rw [this, hf1.2, hf2.2]
      · have hval : a.val - 1 < 8 - (k + 1) := by omega
        have hcon := congrFun heq ⟨a.val - 1, hval⟩
        dsimp only at hcon
        have ha' : (⟨a.val - 1 + 1, by omega⟩ : Fin (8 - k)) = a := Fin.ext (by dsimp only; omega)
        rw [ha'] at hcon; exact congrArg Fin.val hcon
  · rw [if_neg hc]; simp only [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf hf0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hbit := hf.1 ⟨0, by omega⟩
    rw [hf0, Nat.add_zero] at hbit
    apply hc
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hbit, testBit_255 c]; rfl

private lemma cardValid_eq_zero_of_allNonZero8_false (R : Fin 8 → Fin 8 → Fin 8) (k avail : ℕ)
    (hlo : ∀ j : Fin 8, j.val < k → ((avail >>> (8 * j.val)) &&& 255) ≠ 0)
    (hfalse : allNonZero8 avail = false) :
    cardValid R k avail = 0 := by
  unfold cardValid
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ ⟨h1, _, _⟩
  have hall : ∀ j : Fin 8, ((avail >>> (8 * j.val)) &&& 255) ≠ 0 := by
    intro j
    by_cases hjk : j.val < k
    · exact hlo j hjk
    · intro h0
      let a : Fin (8 - k) := ⟨j.val - k, by omega⟩
      have hbit : avail.testBit (8 * j.val + (f a).val) = true := by
        simpa [a, show k + (j.val - k) = j.val by omega] using h1 a
      have := congrArg (fun x => x.testBit (f a).val) h0
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, hbit, testBit_255 (f a)] at this
      exact Bool.noConfusion this
  rw [allNonZero8_of_bytes avail hall] at hfalse
  exact Bool.noConfusion hfalse

-- Fast, uniform pack8 access lemmas for mkP0..mkP4!
private lemma mkP0_get (R : Fin 8 → Fin 8 → Fin 8) (c1 : Fin 8) :
    (mkP0 (rowOf R 0) (rowOf R 1) (rowOf R 2) (rowOf R 3) (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)).get c1 =
    pack8 255 (compatRow (rowOf R 0) (rowOf R 1) c1.val (R 0 c1).val (R 1 c1).val)
              (compatRow (rowOf R 0) (rowOf R 2) c1.val (R 0 c1).val (R 2 c1).val)
              (compatRow (rowOf R 0) (rowOf R 3) c1.val (R 0 c1).val (R 3 c1).val)
              (compatRow (rowOf R 0) (rowOf R 4) c1.val (R 0 c1).val (R 4 c1).val)
              (compatRow (rowOf R 0) (rowOf R 5) c1.val (R 0 c1).val (R 5 c1).val)
              (compatRow (rowOf R 0) (rowOf R 6) c1.val (R 0 c1).val (R 6 c1).val)
              (compatRow (rowOf R 0) (rowOf R 7) c1.val (R 0 c1).val (R 7 c1).val) := by
  fin_cases c1 <;> rfl

private lemma mkP1_get (R : Fin 8 → Fin 8 → Fin 8) (c1 : Fin 8) :
    (mkP1 (rowOf R 1) (rowOf R 2) (rowOf R 3) (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)).get c1 =
    pack8 255 255 (compatRow (rowOf R 1) (rowOf R 2) c1.val (R 1 c1).val (R 2 c1).val)
              (compatRow (rowOf R 1) (rowOf R 3) c1.val (R 1 c1).val (R 3 c1).val)
              (compatRow (rowOf R 1) (rowOf R 4) c1.val (R 1 c1).val (R 4 c1).val)
              (compatRow (rowOf R 1) (rowOf R 5) c1.val (R 1 c1).val (R 5 c1).val)
              (compatRow (rowOf R 1) (rowOf R 6) c1.val (R 1 c1).val (R 6 c1).val)
              (compatRow (rowOf R 1) (rowOf R 7) c1.val (R 1 c1).val (R 7 c1).val) := by
  fin_cases c1 <;> rfl

private lemma mkP2_get (R : Fin 8 → Fin 8 → Fin 8) (c1 : Fin 8) :
    (mkP2 (rowOf R 2) (rowOf R 3) (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)).get c1 =
    pack8 255 255 255 (compatRow (rowOf R 2) (rowOf R 3) c1.val (R 2 c1).val (R 3 c1).val)
              (compatRow (rowOf R 2) (rowOf R 4) c1.val (R 2 c1).val (R 4 c1).val)
              (compatRow (rowOf R 2) (rowOf R 5) c1.val (R 2 c1).val (R 5 c1).val)
              (compatRow (rowOf R 2) (rowOf R 6) c1.val (R 2 c1).val (R 6 c1).val)
              (compatRow (rowOf R 2) (rowOf R 7) c1.val (R 2 c1).val (R 7 c1).val) := by
  fin_cases c1 <;> rfl

private lemma mkP3_get (R : Fin 8 → Fin 8 → Fin 8) (c1 : Fin 8) :
    (mkP3 (rowOf R 3) (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)).get c1 =
    pack8 255 255 255 255 (compatRow (rowOf R 3) (rowOf R 4) c1.val (R 3 c1).val (R 4 c1).val)
              (compatRow (rowOf R 3) (rowOf R 5) c1.val (R 3 c1).val (R 5 c1).val)
              (compatRow (rowOf R 3) (rowOf R 6) c1.val (R 3 c1).val (R 6 c1).val)
              (compatRow (rowOf R 3) (rowOf R 7) c1.val (R 3 c1).val (R 7 c1).val) := by
  fin_cases c1 <;> rfl

private lemma mkP4_get (R : Fin 8 → Fin 8 → Fin 8) (c1 : Fin 8) :
    (mkP4 (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)).get c1 =
    pack8 255 255 255 255 255
              (compatRow (rowOf R 4) (rowOf R 5) c1.val (R 4 c1).val (R 5 c1).val)
              (compatRow (rowOf R 4) (rowOf R 6) c1.val (R 4 c1).val (R 6 c1).val)
              (compatRow (rowOf R 4) (rowOf R 7) c1.val (R 4 c1).val (R 7 c1).val) := by
  fin_cases c1 <;> rfl

private lemma mkP5_get (R : Fin 8 → Fin 8 → Fin 8) (c1 : Fin 8) :
    (mkP5 (rowOf R 5) (rowOf R 6) (rowOf R 7)).get c1 =
    compatRow (rowOf R 5) (rowOf R 6) c1.val (R 5 c1).val (R 6 c1).val +
    compatRow (rowOf R 5) (rowOf R 7) c1.val (R 5 c1).val (R 7 c1).val * 256 := by
  fin_cases c1 <;> rfl

private lemma byte255_of_testBit (x : ℕ) (hx : ∀ c : Fin 8, x.testBit c.val = true) :
    (x &&& 255) = 255 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 8
  · rw [hx ⟨k, hk⟩, Bool.true_and]
  · have : (255 : ℕ).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
    simp [this]

private theorem crossCount_le_countRows (R : Fin 8 → Fin 8 → Fin 8)
    (hRow : ∀ i, Function.Bijective (R i))
    (hCol : ∀ j, Function.Bijective (fun i => R i j)) :
    crossCount R ≤ countRows (rowOf R 0) (rowOf R 1) (rowOf R 2) (rowOf R 3)
                             (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7) := by
  let p0 := mkP0 (rowOf R 0) (rowOf R 1) (rowOf R 2) (rowOf R 3) (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)
  let p1 := mkP1 (rowOf R 1) (rowOf R 2) (rowOf R 3) (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)
  let p2 := mkP2 (rowOf R 2) (rowOf R 3) (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)
  let p3 := mkP3 (rowOf R 3) (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)
  let p4 := mkP4 (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7)
  let p5 := mkP5 (rowOf R 5) (rowOf R 6) (rowOf R 7)
  have hlt := compatRow_lt
  have hp0 : ∀ c1 j c2 : Fin 8, 0 < j.val → (p0.get c1).testBit (8 * j.val + c2.val) =
      (compatRow (rowOf R 0) (rowOf R j) c1.val (R 0 c1).val (R j c1).val).testBit c2.val := by
    intro c1 j c2 hj; rw [mkP0_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> simp_all
  have hp1 : ∀ c1 j c2 : Fin 8, 1 < j.val → (p1.get c1).testBit (8 * j.val + c2.val) =
      (compatRow (rowOf R 1) (rowOf R j) c1.val (R 1 c1).val (R j c1).val).testBit c2.val := by
    intro c1 j c2 hj; rw [mkP1_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> simp_all
  have hp2 : ∀ c1 j c2 : Fin 8, 2 < j.val → (p2.get c1).testBit (8 * j.val + c2.val) =
      (compatRow (rowOf R 2) (rowOf R j) c1.val (R 2 c1).val (R j c1).val).testBit c2.val := by
    intro c1 j c2 hj; rw [mkP2_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> simp_all
  have hp3 : ∀ c1 j c2 : Fin 8, 3 < j.val → (p3.get c1).testBit (8 * j.val + c2.val) =
      (compatRow (rowOf R 3) (rowOf R j) c1.val (R 3 c1).val (R j c1).val).testBit c2.val := by
    intro c1 j c2 hj; rw [mkP3_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> simp_all
  have hp4 : ∀ c1 j c2 : Fin 8, 4 < j.val → (p4.get c1).testBit (8 * j.val + c2.val) =
      (compatRow (rowOf R 4) (rowOf R j) c1.val (R 4 c1).val (R j c1).val).testBit c2.val := by
    intro c1 j c2 hj; rw [mkP4_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> simp_all
  have hlo0 : ∀ c1 j : Fin 8, j.val < 1 → ((p0.get c1 >>> (8 * j.val)) &&& 255) = 255 := by
    intro c1 j hj; apply byte255_of_testBit; intro c; rw [Nat.testBit_shiftRight, mkP0_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> simp_all [testBit_255]
  have hlo1 : ∀ c1 j : Fin 8, j.val < 2 → ((p1.get c1 >>> (8 * j.val)) &&& 255) = 255 := by
    intro c1 j hj; apply byte255_of_testBit; intro c; rw [Nat.testBit_shiftRight, mkP1_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> dsimp only at hj ⊢ <;> (try omega) <;> exact testBit_255 c
  have hlo2 : ∀ c1 j : Fin 8, j.val < 3 → ((p2.get c1 >>> (8 * j.val)) &&& 255) = 255 := by
    intro c1 j hj; apply byte255_of_testBit; intro c; rw [Nat.testBit_shiftRight, mkP2_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> dsimp only at hj ⊢ <;> (try omega) <;> exact testBit_255 c
  have hlo3 : ∀ c1 j : Fin 8, j.val < 4 → ((p3.get c1 >>> (8 * j.val)) &&& 255) = 255 := by
    intro c1 j hj; apply byte255_of_testBit; intro c; rw [Nat.testBit_shiftRight, mkP3_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> dsimp only at hj ⊢ <;> (try omega) <;> exact testBit_255 c
  have hlo4 : ∀ c1 j : Fin 8, j.val < 5 → ((p4.get c1 >>> (8 * j.val)) &&& 255) = 255 := by
    intro c1 j hj; apply byte255_of_testBit; intro c; rw [Nat.testBit_shiftRight, mkP4_get, testBit_pack8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)]
    fin_cases j <;> dsimp only at hj ⊢ <;> (try omega) <;> exact testBit_255 c
  have hp0_lt : ∀ c1 : Fin 8, p0.get c1 < 2 ^ 64 := fun c1 => by
    rw [mkP0_get]; exact pack8_lt _ _ _ _ _ _ _ _ (by omega) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _) (hlt _ _ _ _ _)
  have hand_nz : ∀ (a b : ℕ) (j : Fin 8),
      ((a >>> (8 * j.val)) &&& 255) ≠ 0 →
      ((b >>> (8 * j.val)) &&& 255) = 255 →
      (((a &&& b) >>> (8 * j.val)) &&& 255) ≠ 0 := by
    intro a b j ha hb
    have heq : (((a &&& b) >>> (8 * j.val)) &&& 255) = ((a >>> (8 * j.val)) &&& 255) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hk : k < 8
      · have hb' := congrArg (fun x => x.testBit k) hb
        have h255 := testBit_255 ⟨k, hk⟩
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, h255, Bool.and_true] at hb'
        rw [hb', h255]; simp
      · have h255 : (255 : ℕ).testBit k = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
        simp [h255]
    rw [heq]; exact ha
  have hbit_nz : ∀ (avail k : ℕ) (c : Fin 8),
      ((avail >>> (8 * k)) &&& 255).testBit c.val = true →
      ((avail >>> (8 * k)) &&& 255) ≠ 0 := by
    intro avail k c hc h0; rw [h0, Nat.zero_testBit] at hc; exact Bool.noConfusion hc
  have h5 : ∀ avail : ℕ, avail < 2 ^ 64 → cardValid R 5 avail ≤ dfs5 p5 avail := by
    intro avail havail
    let p5' : R8 ℕ := ⟨p5.v0 <<< 48, p5.v1 <<< 48, p5.v2 <<< 48, p5.v3 <<< 48,
                       p5.v4 <<< 48, p5.v5 <<< 48, p5.v6 <<< 48, p5.v7 <<< 48⟩
    have hp5'_get : ∀ c : Fin 8, p5'.get c = p5.get c <<< 48 := fun c => by fin_cases c <;> rfl
    have hp5' : ∀ c1 j c2 : Fin 8, 5 < j.val →
        (p5'.get c1).testBit (8 * j.val + c2.val) =
        (compatRow (rowOf R 5) (rowOf R j) c1.val (R 5 c1).val (R j c1).val).testBit c2.val := by
      intro c1 j c2 hj
      rw [hp5'_get, Nat.testBit_shiftLeft, mkP5_get]
      simp only [show 48 ≤ 8 * j.val + c2.val by omega, decide_true, Bool.true_and]
      rw [testBit_add_256 _ _ (hlt _ _ _ _ _)]
      fin_cases j <;> dsimp only at hj ⊢ <;> (try omega)
      · simp [show 8 * 6 + c2.val - 48 = c2.val by omega, c2.isLt]
      · simp [show ¬ 8 * 7 + c2.val - 48 < 8 by omega, show 8 * 7 + c2.val - 48 - 8 = c2.val by omega]
    have hstep := cardValid_step R hRow hCol 5 (by omega) avail p5' hp5'
    have hleaf : ∀ c : Fin 8, cardValid R 6 (avail &&& p5'.get c) ≤ leaf6 ((avail >>> 48) &&& p5.get c) := by
      intro c
      have hlt64 : avail &&& p5'.get c < 2 ^ 64 := by
        have := Nat.and_le_left (n := avail) (m := p5'.get c); omega
      have hshr : (avail &&& p5'.get c) >>> 48 = (avail >>> 48) &&& p5.get c := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [hp5'_get]; simp [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      rw [← hshr]; exact cardValid6_le_leaf6 R (avail &&& p5'.get c) hlt64
    calc cardValid R 5 avail
        ≤ ∑ c : Fin 8, if ((avail >>> 40) &&& 255).testBit c.val = true then
            leaf6 ((avail >>> 48) &&& p5.get c) else 0 := by
          refine hstep.trans (Finset.sum_le_sum fun c _ => ?_)
          split_ifs
          · exact hleaf c
          · exact le_rfl
      _ = dfs5 p5 avail := by rw [sum_byte_bits]; rfl
  have hstep_gen : ∀ (k : ℕ) (hk : k < 5) (pk : R8 ℕ) (nextFn : ℕ → ℕ),
      (∀ c1 j c2 : Fin 8, k < j.val → (pk.get c1).testBit (8 * j.val + c2.val) =
        (compatRow (rowOf R ⟨k, by omega⟩) (rowOf R j) c1.val (R ⟨k, by omega⟩ c1).val (R j c1).val).testBit c2.val) →
      (∀ c1 j : Fin 8, j.val < k + 1 → ((pk.get c1 >>> (8 * j.val)) &&& 255) = 255) →
      (∀ a : ℕ, a < 2 ^ 64 → (∀ j : Fin 8, j.val < k + 1 → ((a >>> (8 * j.val)) &&& 255) ≠ 0) →
        cardValid R (k + 1) a ≤ nextFn a) →
      ∀ avail : ℕ, avail < 2 ^ 64 →
      (∀ j : Fin 8, j.val < k → ((avail >>> (8 * j.val)) &&& 255) ≠ 0) →
      cardValid R k avail ≤ ∑ c : Fin 8, if ((avail >>> (8 * k)) &&& 255).testBit c.val = true then
        (let na := avail &&& pk.get c; if allNonZero8 na then nextFn na else 0) else 0 := by
    intro k hk pk nextFn hpk hlo_pk hnext avail havail hlo
    have hstep := cardValid_step R hRow hCol k (by omega) avail pk hpk
    refine hstep.trans (Finset.sum_le_sum fun c _ => ?_)
    split_ifs with hc
    · have hlo' : ∀ j : Fin 8, j.val < k + 1 → (((avail &&& pk.get c) >>> (8 * j.val)) &&& 255) ≠ 0 := by
        intro j hj
        apply hand_nz avail (pk.get c) j _ (hlo_pk c j hj)
        by_cases hjk : j.val < k
        · exact hlo j hjk
        · have hjeq : j.val = k := by omega
          rw [hjeq]; exact hbit_nz avail k c hc
      dsimp only
      cases hnz : allNonZero8 (avail &&& pk.get c)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [cardValid_eq_zero_of_allNonZero8_false R (k + 1) _ hlo' hnz]
      · simp only [↓reduceIte]
        exact hnext _ (by have := Nat.and_le_left (n := avail) (m := pk.get c); omega) hlo'
    · exact le_rfl
  have h4 : ∀ avail : ℕ, avail < 2 ^ 64 → (∀ j : Fin 8, j.val < 4 → ((avail >>> (8 * j.val)) &&& 255) ≠ 0) →
      cardValid R 4 avail ≤ dfs4 p4 p5 avail := fun avail ha hlo =>
    (hstep_gen 4 (by omega) p4 (dfs5 p5) hp4 hlo4 (fun a ha' _ => h5 a ha') avail ha hlo).trans_eq (sum_byte_bits _ _)
  have h3 : ∀ avail : ℕ, avail < 2 ^ 64 → (∀ j : Fin 8, j.val < 3 → ((avail >>> (8 * j.val)) &&& 255) ≠ 0) →
      cardValid R 3 avail ≤ dfs3 p3 p4 p5 avail := fun avail ha hlo =>
    (hstep_gen 3 (by omega) p3 (dfs4 p4 p5) hp3 hlo3 h4 avail ha hlo).trans_eq (sum_byte_bits _ _)
  have h2 : ∀ avail : ℕ, avail < 2 ^ 64 → (∀ j : Fin 8, j.val < 2 → ((avail >>> (8 * j.val)) &&& 255) ≠ 0) →
      cardValid R 2 avail ≤ dfs2 p2 p3 p4 p5 avail := fun avail ha hlo =>
    (hstep_gen 2 (by omega) p2 (dfs3 p3 p4 p5) hp2 hlo2 h3 avail ha hlo).trans_eq (sum_byte_bits _ _)
  have h1 : ∀ avail : ℕ, avail < 2 ^ 64 → (∀ j : Fin 8, j.val < 1 → ((avail >>> (8 * j.val)) &&& 255) ≠ 0) →
      cardValid R 1 avail ≤ dfs1 p1 p2 p3 p4 p5 avail := fun avail ha hlo =>
    (hstep_gen 1 (by omega) p1 (dfs2 p2 p3 p4 p5) hp1 hlo1 h2 avail ha hlo).trans_eq (sum_byte_bits _ _)
  have h0_le : crossCount R ≤ cardValid R 0 (2 ^ 64 - 1) := by
    unfold crossCount cardValid
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card_of_injOn (fun μ : Equiv.Perm (Fin 8) => fun a : Fin 8 => μ a)
    · intro μ hμ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
      refine ⟨?_, fun a b hab => μ.injective.ne hab, fun a b hab => ?_⟩
      · intro a; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      · exact ⟨by simpa using hμ ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩, by simpa using hμ ⟨b.val, b.isLt⟩ ⟨a.val, a.isLt⟩⟩
    · intro μ1 _ μ2 _ h; ext a; exact congrArg Fin.val (congrFun h a)
  have hstep0 := cardValid_step R hRow hCol 0 (by omega) (2 ^ 64 - 1) p0 hp0
  have hand_all : ∀ c : Fin 8, (2 ^ 64 - 1) &&& p0.get c = p0.get c := by
    intro c; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 64
    · simp [hk]
    · have : p0.get c < 2 ^ k := by
        have := hp0_lt c; have : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
      simp [hk, Nat.testBit_lt_two_pow this]
  calc crossCount R
      ≤ cardValid R 0 (2 ^ 64 - 1) := h0_le
    _ ≤ ∑ c : Fin 8, if (((2 ^ 64 - 1) >>> 0) &&& 255).testBit c.val = true then
          cardValid R 1 ((2 ^ 64 - 1) &&& p0.get c) else 0 := hstep0
    _ ≤ ∑ c : Fin 8, dfs1 p1 p2 p3 p4 p5 (p0.get c) := by
        apply Finset.sum_le_sum; intro c _
        split_ifs
        · rw [hand_all c]
          exact h1 (p0.get c) (hp0_lt c) (fun j hj => by rw [hlo0 c j hj]; omega)
        · exact Nat.zero_le _
    _ = countRows (rowOf R 0) (rowOf R 1) (rowOf R 2) (rowOf R 3)
                  (rowOf R 4) (rowOf R 5) (rowOf R 6) (rowOf R 7) := by
        rw [Fin.sum_univ_eight]
        unfold countRows
        dsimp only [p0, p1, p2, p3, p4, p5]
        have hg0 : ∀ x : R8 ℕ, x.get 0 = x.v0 := fun _ => rfl
        have hg1 : ∀ x : R8 ℕ, x.get 1 = x.v1 := fun _ => rfl
        have hg2 : ∀ x : R8 ℕ, x.get 2 = x.v2 := fun _ => rfl
        have hg3 : ∀ x : R8 ℕ, x.get 3 = x.v3 := fun _ => rfl
        have hg4 : ∀ x : R8 ℕ, x.get 4 = x.v4 := fun _ => rfl
        have hg5 : ∀ x : R8 ℕ, x.get 5 = x.v5 := fun _ => rfl
        have hg6 : ∀ x : R8 ℕ, x.get 6 = x.v6 := fun _ => rfl
        have hg7 : ∀ x : R8 ℕ, x.get 7 = x.v7 := fun _ => rfl
        rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7]


/-! ### Part 4: Per-group canonicalization and batched kernel verification -/

private lemma fin8_cases (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  fin_cases x <;> simp

private def toR8 (e : Equiv.Perm (Fin 8)) : R8 ℕ :=
  ⟨(e 0).val, (e 1).val, (e 2).val, (e 3).val, (e 4).val, (e 5).val, (e 6).val, (e 7).val⟩

private lemma toR8_get (e : Equiv.Perm (Fin 8)) (x : Fin 8) : (toR8 e).get x = (e x).val := by
  fin_cases x <;> rfl

private def rowOfGroup (g : Group5) (e : R8 ℕ) (i : Fin 8) : R8 ℕ :=
  ⟨e.get (g.mul i 0), e.get (g.mul i 1), e.get (g.mul i 2), e.get (g.mul i 3),
   e.get (g.mul i 4), e.get (g.mul i 5), e.get (g.mul i 6), e.get (g.mul i 7)⟩

private lemma rowOfGroup_toR8 (g : Group5) (e : Equiv.Perm (Fin 8)) (i : Fin 8) :
    rowOfGroup g (toR8 e) i = rowOf (fun i j => e (g.mul i j)) i := by
  simp [rowOfGroup, rowOf, toR8_get]

private def checkPerm (g : Group5) (e : R8 ℕ) : Bool :=
  Nat.ble (countRows
    (rowOfGroup g e 0) (rowOfGroup g e 1) (rowOfGroup g e 2) (rowOfGroup g e 3)
    (rowOfGroup g e 4) (rowOfGroup g e 5) (rowOfGroup g e 6) (rowOfGroup g e 7)) 268

private lemma g_mul_assoc (g : Group5) (a b c : Fin 8) : g.mul (g.mul a b) c = g.mul a (g.mul b c) := by
  cases g <;> revert a b c <;> decide
private lemma g_zero_mul (g : Group5) (a : Fin 8) : g.mul 0 a = a := by
  cases g <;> revert a <;> decide
private lemma g_mul_zero (g : Group5) (a : Fin 8) : g.mul a 0 = a := by
  cases g <;> revert a <;> decide
private lemma g_mul_inv (g : Group5) (a : Fin 8) : g.mul a (g.inv a) = 0 := by
  cases g <;> revert a <;> decide
private lemma g_inv_mul (g : Group5) (a : Fin 8) : g.mul (g.inv a) a = 0 := by
  cases g <;> revert a <;> decide
private lemma g_inv_inv (g : Group5) (a : Fin 8) : g.inv (g.inv a) = a := by
  cases g <;> revert a <;> decide

private def leftMul (g : Group5) (a : Fin 8) : Equiv.Perm (Fin 8) where
  toFun x := g.mul a x
  invFun x := g.mul (g.inv a) x
  left_inv x := by dsimp only; rw [← g_mul_assoc, g_inv_mul, g_zero_mul]
  right_inv x := by dsimp only; rw [← g_mul_assoc, g_mul_inv, g_zero_mul]

private def rightMul (g : Group5) (a : Fin 8) : Equiv.Perm (Fin 8) where
  toFun x := g.mul x a
  invFun x := g.mul x (g.inv a)
  left_inv x := by dsimp only; rw [g_mul_assoc, g_mul_inv, g_mul_zero]
  right_inv x := by dsimp only; rw [g_mul_assoc, g_inv_mul, g_mul_zero]

private lemma checkPerm_sound (g : Group5) (e : Equiv.Perm (Fin 8))
    (h : checkPerm g (toR8 e) = true) :
    crossCount (fun i j => e (g.mul i j)) ≤ 268 := by
  have hle : countRows (rowOfGroup g (toR8 e) 0) (rowOfGroup g (toR8 e) 1)
      (rowOfGroup g (toR8 e) 2) (rowOfGroup g (toR8 e) 3)
      (rowOfGroup g (toR8 e) 4) (rowOfGroup g (toR8 e) 5)
      (rowOfGroup g (toR8 e) 6) (rowOfGroup g (toR8 e) 7) ≤ 268 := Nat.ble_eq.mp h
  rw [rowOfGroup_toR8, rowOfGroup_toR8, rowOfGroup_toR8, rowOfGroup_toR8,
      rowOfGroup_toR8, rowOfGroup_toR8, rowOfGroup_toR8, rowOfGroup_toR8] at hle
  have hRow : ∀ i, Function.Bijective (fun j => e (g.mul i j)) := fun i =>
    e.bijective.comp (leftMul g i).bijective
  have hCol : ∀ j, Function.Bijective (fun i => e (g.mul i j)) := fun j =>
    e.bijective.comp (rightMul g j).bijective
  exact (crossCount_le_countRows (fun i j => e (g.mul i j)) hRow hCol).trans hle

private lemma crossCount_shift (g : Group5) (e : Equiv.Perm (Fin 8)) (a : Fin 8) :
    crossCount (fun i j => ((leftMul g a).trans e) (g.mul i j)) =
    crossCount (fun i j => e (g.mul i j)) := by
  have h : (fun i j => ((leftMul g a).trans e) (g.mul i j)) =
      (fun i j => e (g.mul ((leftMul g a) i) j)) := by
    funext i j; simp [leftMul, g_mul_assoc]
  rw [h]
  exact crossCount_relabel (fun i j => e (g.mul i j)) (leftMul g a) (Equiv.refl _)

private def isAut (g : Group5) (φ : Equiv.Perm (Fin 8)) : Prop :=
  ∀ x y, φ (g.mul x y) = g.mul (φ x) (φ y)

private lemma isAut_zero {g : Group5} {φ : Equiv.Perm (Fin 8)} (hφ : isAut g φ) : φ 0 = 0 := by
  have h := hφ 0 0
  rw [g_zero_mul] at h
  have := congrArg (g.mul (g.inv (φ 0))) h
  rw [g_inv_mul, ← g_mul_assoc, g_inv_mul, g_zero_mul] at this
  exact this.symm

private lemma isAut_inv {g : Group5} {φ : Equiv.Perm (Fin 8)} (hφ : isAut g φ) (x : Fin 8) :
    φ (g.inv x) = g.inv (φ x) := by
  have h := hφ x (g.inv x)
  rw [g_mul_inv, isAut_zero hφ] at h
  have := congrArg (g.mul (g.inv (φ x))) h
  rw [g_mul_zero, ← g_mul_assoc, g_inv_mul, g_zero_mul] at this
  exact this.symm

private lemma isAut_symm {g : Group5} {φ : Equiv.Perm (Fin 8)} (hφ : isAut g φ) : isAut g φ.symm := by
  intro x y
  apply φ.injective
  rw [Equiv.apply_symm_apply, hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma isAut_trans {g : Group5} {φ ψ : Equiv.Perm (Fin 8)}
    (hφ : isAut g φ) (hψ : isAut g ψ) : isAut g (φ.trans ψ) := by
  intro x y; simp only [Equiv.trans_apply]; rw [hφ, hψ]

private lemma crossCount_aut (g : Group5) (e φ : Equiv.Perm (Fin 8)) (hφ : isAut g φ) :
    crossCount (fun i j => (φ.trans e) (g.mul i j)) =
    crossCount (fun i j => e (g.mul i j)) := by
  have h : (fun i j => (φ.trans e) (g.mul i j)) = (fun i j => e (g.mul (φ i) (φ j))) := by
    funext i j; simp only [Equiv.trans_apply]; rw [hφ]
  rw [h]
  exact crossCount_relabel (fun i j => e (g.mul i j)) φ φ

private def conjAut (g : Group5) (a : Fin 8) : Equiv.Perm (Fin 8) where
  toFun x := g.mul a (g.mul x (g.inv a))
  invFun x := g.mul (g.inv a) (g.mul x a)
  left_inv x := by cases g <;> revert a x <;> decide
  right_inv x := by cases g <;> revert a x <;> decide

private lemma isAut_conjAut (g : Group5) (a : Fin 8) : isAut g (conjAut g a) := by
  intro x y; simp only [conjAut, Equiv.coe_fn_mk]
  cases g <;> revert a x y <;> decide

private def revInvShiftPerm (g : Group5) (e : Equiv.Perm (Fin 8)) : Equiv.Perm (Fin 8) where
  toFun x := Fin.rev (e (g.inv (g.mul (g.inv (e.symm 7)) x)))
  invFun y := g.mul (e.symm 7) (g.inv (e.symm (Fin.rev y)))
  left_inv x := by
    dsimp only; simp [Fin.rev_rev, g_inv_inv, ← g_mul_assoc, g_mul_inv, g_zero_mul]
  right_inv y := by
    dsimp only; simp [← g_mul_assoc, g_inv_mul, g_zero_mul, g_inv_inv, Fin.rev_rev]

private lemma revInvShiftPerm_zero (g : Group5) (e : Equiv.Perm (Fin 8)) :
    revInvShiftPerm g e 0 = 0 := by
  simp [revInvShiftPerm, g_mul_zero, g_inv_inv]

private lemma crossCount_revInvShiftPerm (g : Group5) (e : Equiv.Perm (Fin 8)) :
    crossCount (fun i j => revInvShiftPerm g e (g.mul i j)) =
    crossCount (fun i j => e (g.mul i j)) := by
  let a := g.inv (e.symm 7)
  have h1 : (fun i j => revInvShiftPerm g e (g.mul i j)) =
      (fun i j => Fin.rev (e (g.inv (g.mul ((leftMul g a) i) j)))) := by
    funext i j; simp [revInvShiftPerm, leftMul, a, g_mul_assoc]
  rw [h1]
  have hrel := crossCount_relabel (fun i j => Fin.rev (e (g.inv (g.mul i j)))) (leftMul g a) (Equiv.refl _)
  simp only [Equiv.refl_apply] at hrel
  rw [hrel]
  exact crossCount_rev_inv g e

private lemma revInvShiftPerm_comm_aut (g : Group5) (e φ : Equiv.Perm (Fin 8)) (hφ : isAut g φ) :
    revInvShiftPerm g (φ.trans e) = φ.trans (revInvShiftPerm g e) := by
  ext x
  simp only [revInvShiftPerm, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_trans_apply]
  have h1 : φ (g.inv (g.mul (g.inv (φ.symm (e.symm 7))) x)) =
      g.inv (g.mul (g.inv (e.symm 7)) (φ x)) := by
    rw [isAut_inv hφ, hφ, isAut_inv hφ, Equiv.apply_symm_apply]
  rw [h1]

private lemma revInvShiftPerm_invol (g : Group5) (e : Equiv.Perm (Fin 8)) (h0 : e 0 = 0) :
    revInvShiftPerm g (revInvShiftPerm g e) = (conjAut g (g.inv (e.symm 7))).trans e := by
  let a := g.inv (e.symm 7)
  have h7 : (revInvShiftPerm g e).symm 7 = g.inv a := by
    apply (revInvShiftPerm g e).injective
    rw [Equiv.apply_symm_apply]
    simp only [revInvShiftPerm, Equiv.coe_fn_mk, a, g_inv_inv, g_inv_mul]
    have hinv0 : g.inv 0 = 0 := by cases g <;> decide
    rw [hinv0, h0]; rfl
  have hstep : ∀ x, revInvShiftPerm g (revInvShiftPerm g e) x =
      Fin.rev (revInvShiftPerm g e (g.inv (g.mul (g.inv ((revInvShiftPerm g e).symm 7)) x))) := fun _ => rfl
  ext x
  rw [hstep, h7]
  simp only [revInvShiftPerm, conjAut, Equiv.coe_fn_mk, Equiv.trans_apply, a, g_inv_inv, Fin.rev_rev]
  have hgrp : ∀ u v : Fin 8, g.inv (g.mul u (g.inv (g.mul u v))) = g.mul u (g.mul v (g.inv u)) := by
    cases g <;> decide
  apply congrArg (fun z => (e z).val)
  simpa [g_inv_inv] using hgrp (g.inv (e.symm 7)) x

private def findIdx7 (r : R8 ℕ) : Fin 8 :=
  if Nat.beq r.v0 7 then 0 else
  if Nat.beq r.v1 7 then 1 else
  if Nat.beq r.v2 7 then 2 else
  if Nat.beq r.v3 7 then 3 else
  if Nat.beq r.v4 7 then 4 else
  if Nat.beq r.v5 7 then 5 else
  if Nat.beq r.v6 7 then 6 else 7

private lemma findIdx7_toR8 (e : Equiv.Perm (Fin 8)) : findIdx7 (toR8 e) = e.symm 7 := by
  have h7 : (e (e.symm 7)).val = 7 := by simp
  have hne : ∀ i : Fin 8, (e i).val = 7 ↔ i = e.symm 7 := fun i => by
    constructor
    · intro h; apply e.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
    · intro h; subst h; exact h7
  unfold findIdx7 toR8
  rcases fin8_cases (e.symm 7) with h | h | h | h | h | h | h | h <;>
    simp [Nat.beq_eq, hne, h]

private def revInvShiftR8 (g : Group5) (r : R8 ℕ) : R8 ℕ :=
  let a := g.inv (findIdx7 r)
  ⟨7 - r.get (g.inv (g.mul a 0)), 7 - r.get (g.inv (g.mul a 1)),
   7 - r.get (g.inv (g.mul a 2)), 7 - r.get (g.inv (g.mul a 3)),
   7 - r.get (g.inv (g.mul a 4)), 7 - r.get (g.inv (g.mul a 5)),
   7 - r.get (g.inv (g.mul a 6)), 7 - r.get (g.inv (g.mul a 7))⟩

private lemma val_rev_fin8 (x : Fin 8) : (Fin.rev x).val = 7 - x.val := by
  simp [Fin.val_rev]

private lemma toR8_revInvShiftPerm (g : Group5) (e : Equiv.Perm (Fin 8)) :
    toR8 (revInvShiftPerm g e) = revInvShiftR8 g (toR8 e) := by
  simp only [revInvShiftR8, findIdx7_toR8, toR8_get]
  simp only [toR8, revInvShiftPerm, Equiv.coe_fn_mk, val_rev_fin8]

private def lexKey (r : R8 ℕ) : ℕ :=
  (((((r.v1 * 8 + r.v2) * 8 + r.v3) * 8 + r.v4) * 8 + r.v5) * 8 + r.v6) * 8 + r.v7

-- Explicit Aut(G) families for Z8, Z42, D4, Q8

private def autZ8Fn (a x : Fin 8) : Fin 8 := ⟨(a.val * x.val) % 8, by omega⟩

private def autZ42Fn (a b x : Fin 8) : Fin 8 :=
  let ak := match x.val % 4 with
    | 0 => (0 : Fin 8)
    | 1 => a
    | 2 => mulZ42 a a
    | _ => mulZ42 (mulZ42 a a) a
  if x.val < 4 then ak else mulZ42 ak b

private def autD4Fn (a b x : Fin 8) : Fin 8 :=
  let ak := match x.val % 4 with
    | 0 => (0 : Fin 8)
    | 1 => a
    | 2 => mulD4 a a
    | _ => mulD4 (mulD4 a a) a
  if x.val < 4 then ak else mulD4 ak b

private def autQ8Fn (u v x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => u
  | 3 => invQ8 u
  | 4 => v
  | 5 => invQ8 v
  | 6 => mulQ8 u v
  | _ => invQ8 (mulQ8 u v)

private def isAutCanon (g : Group5) (r : R8 ℕ) : Bool :=
  match g with
  | .Z8 => Nat.ble (r.v1 + 1) r.v3 && Nat.ble (r.v1 + 1) r.v5 && Nat.ble (r.v1 + 1) r.v7
  | .Z42 => Nat.ble (r.v1 + 1) r.v3 && Nat.ble (r.v1 + 1) r.v5 && Nat.ble (r.v1 + 1) r.v7 &&
            Nat.ble (r.v4 + 1) r.v6
  | .D4 => Nat.ble (r.v1 + 1) r.v3 &&
           Nat.ble (r.v4 + 1) r.v5 && Nat.ble (r.v4 + 1) r.v6 && Nat.ble (r.v4 + 1) r.v7
  | .Q8 => Nat.ble (r.v2 + 1) r.v3 && Nat.ble (r.v2 + 1) r.v4 && Nat.ble (r.v2 + 1) r.v5 &&
           Nat.ble (r.v2 + 1) r.v6 && Nat.ble (r.v2 + 1) r.v7 &&
           Nat.ble (r.v4 + 1) r.v5 && Nat.ble (r.v4 + 1) r.v6 && Nat.ble (r.v4 + 1) r.v7
  | .Z23 => Nat.beq r.v1 1 && Nat.beq r.v2 2 &&
            (Nat.beq r.v4 3 || (Nat.beq r.v3 3 && Nat.beq r.v4 4))

private def minIdx2 (r : R8 ℕ) (i0 i1 : Fin 8) : Fin 8 :=
  if Nat.ble (r.get i0) (r.get i1) then i0 else i1

private def minIdx4 (r : R8 ℕ) (i0 i1 i2 i3 : Fin 8) : Fin 8 :=
  minIdx2 r (minIdx2 r (minIdx2 r i0 i1) i2) i3

private def minIdx6 (r : R8 ℕ) : Fin 8 :=
  minIdx2 r (minIdx2 r (minIdx2 r (minIdx2 r (minIdx2 r 2 3) 4) 5) 6) 7

private def minIdx4OfQ8 (r : R8 ℕ) (u : Fin 8) : Fin 8 :=
  if u.val < 4 then minIdx4 r 4 5 6 7
  else if u.val < 6 then minIdx4 r 2 3 6 7
  else minIdx4 r 2 3 4 5

private def applyFnR8 (f : Fin 8 → Fin 8) (r : R8 ℕ) : R8 ℕ :=
  ⟨r.get (f 0), r.get (f 1), r.get (f 2), r.get (f 3),
   r.get (f 4), r.get (f 5), r.get (f 6), r.get (f 7)⟩

private def canonAut (g : Group5) (r : R8 ℕ) : R8 ℕ :=
  match g with
  | .Z8 => applyFnR8 (autZ8Fn (minIdx4 r 1 3 5 7)) r
  | .Z42 => applyFnR8 (autZ42Fn (minIdx4 r 1 3 5 7) (minIdx2 r 4 6)) r
  | .D4 => applyFnR8 (autD4Fn (minIdx2 r 1 3) (minIdx4 r 4 5 6 7)) r
  | .Q8 =>
    let u := minIdx6 r
    let v := minIdx4OfQ8 r u
    applyFnR8 (autQ8Fn u v) r
  | .Z23 => r

private def isCanon (g : Group5) (r : R8 ℕ) : Bool :=
  match g with
  | .Z23 => isAutCanon .Z23 r
  | _ => isAutCanon g r && Nat.ble (lexKey r) (lexKey (canonAut g (revInvShiftR8 g r)))

private lemma minIdx2_mem (r : R8 ℕ) (i0 i1 : Fin 8) :
    minIdx2 r i0 i1 = i0 ∨ minIdx2 r i0 i1 = i1 := by
  unfold minIdx2; split_ifs <;> simp

private lemma minIdx2_le (r : R8 ℕ) (i0 i1 : Fin 8) :
    r.get (minIdx2 r i0 i1) ≤ r.get i0 ∧ r.get (minIdx2 r i0 i1) ≤ r.get i1 := by
  unfold minIdx2; split_ifs with h
  · exact ⟨le_rfl, Nat.ble_eq.mp h⟩
  · have := (ble_eq_false_iff _ _).mp (Bool.eq_false_iff.mpr h); exact ⟨by omega, le_rfl⟩

private lemma minIdx4_mem (r : R8 ℕ) (i0 i1 i2 i3 : Fin 8) :
    minIdx4 r i0 i1 i2 i3 = i0 ∨ minIdx4 r i0 i1 i2 i3 = i1 ∨
    minIdx4 r i0 i1 i2 i3 = i2 ∨ minIdx4 r i0 i1 i2 i3 = i3 := by
  unfold minIdx4
  rcases minIdx2_mem r (minIdx2 r (minIdx2 r i0 i1) i2) i3 with h | h
  · rw [h]
    rcases minIdx2_mem r (minIdx2 r i0 i1) i2 with h' | h'
    · rw [h']
      rcases minIdx2_mem r i0 i1 with h'' | h'' <;> simp [h'']
    · simp [h']
  · simp [h]

private lemma minIdx4_le (r : R8 ℕ) (i0 i1 i2 i3 : Fin 8) :
    r.get (minIdx4 r i0 i1 i2 i3) ≤ r.get i0 ∧
    r.get (minIdx4 r i0 i1 i2 i3) ≤ r.get i1 ∧
    r.get (minIdx4 r i0 i1 i2 i3) ≤ r.get i2 ∧
    r.get (minIdx4 r i0 i1 i2 i3) ≤ r.get i3 := by
  unfold minIdx4
  have h3 := minIdx2_le r (minIdx2 r (minIdx2 r i0 i1) i2) i3
  have h2 := minIdx2_le r (minIdx2 r i0 i1) i2
  have h1 := minIdx2_le r i0 i1
  omega

private lemma minIdx6_mem (r : R8 ℕ) :
    minIdx6 r = 2 ∨ minIdx6 r = 3 ∨ minIdx6 r = 4 ∨
    minIdx6 r = 5 ∨ minIdx6 r = 6 ∨ minIdx6 r = 7 := by
  unfold minIdx6
  rcases minIdx2_mem r (minIdx2 r (minIdx2 r (minIdx2 r (minIdx2 r 2 3) 4) 5) 6) 7 with h7 | h7
  · rw [h7]
    rcases minIdx2_mem r (minIdx2 r (minIdx2 r (minIdx2 r 2 3) 4) 5) 6 with h6 | h6
    · rw [h6]
      rcases minIdx2_mem r (minIdx2 r (minIdx2 r 2 3) 4) 5 with h5 | h5
      · rw [h5]
        rcases minIdx2_mem r (minIdx2 r 2 3) 4 with h4 | h4
        · rw [h4]
          rcases minIdx2_mem r 2 3 with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))

private lemma minIdx6_le (r : R8 ℕ) :
    r.get (minIdx6 r) ≤ r.get 2 ∧ r.get (minIdx6 r) ≤ r.get 3 ∧ r.get (minIdx6 r) ≤ r.get 4 ∧
    r.get (minIdx6 r) ≤ r.get 5 ∧ r.get (minIdx6 r) ≤ r.get 6 ∧ r.get (minIdx6 r) ≤ r.get 7 := by
  unfold minIdx6
  have h5 := minIdx2_le r (minIdx2 r (minIdx2 r (minIdx2 r (minIdx2 r 2 3) 4) 5) 6) 7
  have h4 := minIdx2_le r (minIdx2 r (minIdx2 r (minIdx2 r 2 3) 4) 5) 6
  have h3 := minIdx2_le r (minIdx2 r (minIdx2 r 2 3) 4) 5
  have h2 := minIdx2_le r (minIdx2 r 2 3) 4
  have h1 := minIdx2_le r 2 3
  omega

-- Automorphism constructors + characterization for Z8, Z42, D4, Q8

private lemma autZ8_ok (a : Fin 8) (ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) :
    Function.Bijective (autZ8Fn a) ∧ ∀ x y, autZ8Fn a (mulZ8 x y) = mulZ8 (autZ8Fn a x) (autZ8Fn a y) := by
  rcases ha with rfl | rfl | rfl | rfl <;> decide

private lemma autZ42_ok (a b : Fin 8) (ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) (hb : b = 4 ∨ b = 6) :
    Function.Bijective (autZ42Fn a b) ∧ ∀ x y, autZ42Fn a b (mulZ42 x y) = mulZ42 (autZ42Fn a b x) (autZ42Fn a b y) := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private lemma autD4_ok (a b : Fin 8) (ha : a = 1 ∨ a = 3) (hb : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) :
    Function.Bijective (autD4Fn a b) ∧ ∀ x y, autD4Fn a b (mulD4 x y) = mulD4 (autD4Fn a b x) (autD4Fn a b y) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide

private lemma autQ8_ok (u v : Fin 8)
    (hu : u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7)
    (hv : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7)
    (hne : v ≠ u ∧ v ≠ invQ8 u) :
    Function.Bijective (autQ8Fn u v) ∧ ∀ x y, autQ8Fn u v (mulQ8 x y) = mulQ8 (autQ8Fn u v x) (autQ8Fn u v y) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne.1 | exact absurd rfl hne.2 | decide

private lemma eq_of_isAut_Z8 (φ : Equiv.Perm (Fin 8)) (hφ : isAut .Z8 φ) :
    (φ 1 = 1 ∨ φ 1 = 3 ∨ φ 1 = 5 ∨ φ 1 = 7) ∧ ∀ x, φ x = autZ8Fn (φ 1) x := by
  have h0 : φ 0 = 0 := isAut_zero hφ
  have h2 : φ 2 = mulZ8 (φ 1) (φ 1) := hφ 1 1
  have h4 : φ 4 = mulZ8 (φ 2) (φ 2) := hφ 2 2
  have hne4 : φ 4 ≠ 0 := fun h => by have := φ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h1 : φ 1 = 1 ∨ φ 1 = 3 ∨ φ 1 = 5 ∨ φ 1 = 7 := by
    rcases fin8_cases (φ 1) with h | h | h | h | h | h | h | h
    · exfalso; rw [h2, h] at h4; exact hne4 (by simpa [mulZ8] using h4)
    · exact Or.inl h
    · exfalso; rw [h2, h] at h4; exact hne4 (by simpa [mulZ8] using h4)
    · exact Or.inr (Or.inl h)
    · exfalso; rw [h2, h] at h4; exact hne4 (by simpa [mulZ8] using h4)
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; rw [h2, h] at h4; exact hne4 (by simpa [mulZ8] using h4)
    · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨h1, fun x => ?_⟩
  have h3 : φ 3 = mulZ8 (φ 2) (φ 1) := hφ 2 1
  have h5 : φ 5 = mulZ8 (φ 4) (φ 1) := hφ 4 1
  have h6 : φ 6 = mulZ8 (φ 5) (φ 1) := hφ 5 1
  have h7 : φ 7 = mulZ8 (φ 6) (φ 1) := hφ 6 1
  rcases h1 with h | h | h | h <;> fin_cases x <;>
    simp [h0, h2, h3, h4, h5, h6, h7, h, autZ8Fn, mulZ8]

private lemma eq_of_isAut_Z42 (φ : Equiv.Perm (Fin 8)) (hφ : isAut .Z42 φ) :
    (φ 1 = 1 ∨ φ 1 = 3 ∨ φ 1 = 5 ∨ φ 1 = 7) ∧ (φ 4 = 4 ∨ φ 4 = 6) ∧
    ∀ x, φ x = autZ42Fn (φ 1) (φ 4) x := by
  have h0 : φ 0 = 0 := isAut_zero hφ
  have h2 : φ 2 = mulZ42 (φ 1) (φ 1) := hφ 1 1
  have hne2 : φ 2 ≠ 0 := fun h => by have := φ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h1 : φ 1 = 1 ∨ φ 1 = 3 ∨ φ 1 = 5 ∨ φ 1 = 7 := by
    rcases fin8_cases (φ 1) with h | h | h | h | h | h | h | h
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulZ42] using h2)
    · exact Or.inl h
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulZ42] using h2)
    · exact Or.inr (Or.inl h)
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulZ42] using h2)
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulZ42] using h2)
    · exact Or.inr (Or.inr (Or.inr h))
  have h2val : φ 2 = 2 := by rcases h1 with h | h | h | h <;> rw [h2, h] <;> decide
  have h4sq : mulZ42 (φ 4) (φ 4) = 0 := (hφ 4 4).symm.trans h0
  have h4ne0 : φ 4 ≠ 0 := fun h => by have := φ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h4ne2 : φ 4 ≠ 2 := fun h => by have := φ.injective (h.trans h2val.symm); exact absurd this (by decide)
  have h4 : φ 4 = 4 ∨ φ 4 = 6 := by
    rcases fin8_cases (φ 4) with h | h | h | h | h | h | h | h
    · exact absurd h h4ne0
    · exfalso; rw [h] at h4sq; exact absurd h4sq (by decide)
    · exact absurd h h4ne2
    · exfalso; rw [h] at h4sq; exact absurd h4sq (by decide)
    · exact Or.inl h
    · exfalso; rw [h] at h4sq; exact absurd h4sq (by decide)
    · exact Or.inr h
    · exfalso; rw [h] at h4sq; exact absurd h4sq (by decide)
  refine ⟨h1, h4, fun x => ?_⟩
  have h3 : φ 3 = mulZ42 (φ 2) (φ 1) := hφ 2 1
  have h5 : φ 5 = mulZ42 (φ 1) (φ 4) := hφ 1 4
  have h6 : φ 6 = mulZ42 (φ 2) (φ 4) := hφ 2 4
  have h7 : φ 7 = mulZ42 (φ 3) (φ 4) := hφ 3 4
  rcases h1 with h1' | h1' | h1' | h1' <;> rcases h4 with h4' | h4' <;> fin_cases x <;>
    simp [h0, h2, h3, h5, h6, h7, h1', h4', autZ42Fn, mulZ42]

private lemma eq_of_isAut_D4 (φ : Equiv.Perm (Fin 8)) (hφ : isAut .D4 φ) :
    (φ 1 = 1 ∨ φ 1 = 3) ∧ (φ 4 = 4 ∨ φ 4 = 5 ∨ φ 4 = 6 ∨ φ 4 = 7) ∧
    ∀ x, φ x = autD4Fn (φ 1) (φ 4) x := by
  have h0 : φ 0 = 0 := isAut_zero hφ
  have h2 : φ 2 = mulD4 (φ 1) (φ 1) := hφ 1 1
  have hne2 : φ 2 ≠ 0 := fun h => by have := φ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h1 : φ 1 = 1 ∨ φ 1 = 3 := by
    rcases fin8_cases (φ 1) with h | h | h | h | h | h | h | h
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulD4] using h2)
    · exact Or.inl h
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulD4] using h2)
    · exact Or.inr h
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulD4] using h2)
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulD4] using h2)
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulD4] using h2)
    · exfalso; rw [h] at h2; exact hne2 (by simpa [mulD4] using h2)
  have h2val : φ 2 = 2 := by rcases h1 with h | h <;> rw [h2, h] <;> decide
  have h4sq : mulD4 (φ 4) (φ 4) = 0 := (hφ 4 4).symm.trans h0
  have h4ne0 : φ 4 ≠ 0 := fun h => by have := φ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h4ne2 : φ 4 ≠ 2 := fun h => by have := φ.injective (h.trans h2val.symm); exact absurd this (by decide)
  have h4 : φ 4 = 4 ∨ φ 4 = 5 ∨ φ 4 = 6 ∨ φ 4 = 7 := by
    rcases fin8_cases (φ 4) with h | h | h | h | h | h | h | h
    · exact absurd h h4ne0
    · exfalso; rw [h] at h4sq; exact absurd h4sq (by decide)
    · exact absurd h h4ne2
    · exfalso; rw [h] at h4sq; exact absurd h4sq (by decide)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨h1, h4, fun x => ?_⟩
  have h3 : φ 3 = mulD4 (φ 2) (φ 1) := hφ 2 1
  have h5 : φ 5 = mulD4 (φ 1) (φ 4) := hφ 1 4
  have h6 : φ 6 = mulD4 (φ 2) (φ 4) := hφ 2 4
  have h7 : φ 7 = mulD4 (φ 3) (φ 4) := hφ 3 4
  rcases h1 with h1' | h1' <;> rcases h4 with h4' | h4' | h4' | h4' <;> fin_cases x <;>
    simp [h0, h2, h3, h5, h6, h7, h1', h4', autD4Fn, mulD4]

private lemma eq_of_isAut_Q8 (φ : Equiv.Perm (Fin 8)) (hφ : isAut .Q8 φ) :
    (φ 2 = 2 ∨ φ 2 = 3 ∨ φ 2 = 4 ∨ φ 2 = 5 ∨ φ 2 = 6 ∨ φ 2 = 7) ∧
    (φ 4 = 2 ∨ φ 4 = 3 ∨ φ 4 = 4 ∨ φ 4 = 5 ∨ φ 4 = 6 ∨ φ 4 = 7) ∧
    (φ 4 ≠ φ 2 ∧ φ 4 ≠ invQ8 (φ 2)) ∧
    ∀ x, φ x = autQ8Fn (φ 2) (φ 4) x := by
  have h0 : φ 0 = 0 := isAut_zero hφ
  have h1sq : mulQ8 (φ 1) (φ 1) = 0 := (hφ 1 1).symm.trans h0
  have h1ne0 : φ 1 ≠ 0 := fun h => by have := φ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h1 : φ 1 = 1 := by
    rcases fin8_cases (φ 1) with h | h | h | h | h | h | h | h
    · exact absurd h h1ne0
    · exact h
    all_goals (exfalso; rw [h] at h1sq; exact absurd h1sq (by decide))
  have h2ne0 : φ 2 ≠ 0 := fun h => by have := φ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h2ne1 : φ 2 ≠ 1 := fun h => by have := φ.injective (h.trans h1.symm); exact absurd this (by decide)
  have h2 : φ 2 = 2 ∨ φ 2 = 3 ∨ φ 2 = 4 ∨ φ 2 = 5 ∨ φ 2 = 6 ∨ φ 2 = 7 := by
    rcases fin8_cases (φ 2) with h | h | h | h | h | h | h | h
    · exact absurd h h2ne0
    · exact absurd h h2ne1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have h4ne0 : φ 4 ≠ 0 := fun h => by have := φ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h4ne1 : φ 4 ≠ 1 := fun h => by have := φ.injective (h.trans h1.symm); exact absurd this (by decide)
  have h4 : φ 4 = 2 ∨ φ 4 = 3 ∨ φ 4 = 4 ∨ φ 4 = 5 ∨ φ 4 = 6 ∨ φ 4 = 7 := by
    rcases fin8_cases (φ 4) with h | h | h | h | h | h | h | h
    · exact absurd h h4ne0
    · exact absurd h h4ne1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have h3 : φ 3 = invQ8 (φ 2) := isAut_inv hφ 2
  have h5 : φ 5 = invQ8 (φ 4) := isAut_inv hφ 4
  have h6 : φ 6 = mulQ8 (φ 2) (φ 4) := hφ 2 4
  have h7 : φ 7 = invQ8 (mulQ8 (φ 2) (φ 4)) := by
    have := isAut_inv hφ 6; rw [h6] at this; exact this
  have hne : φ 4 ≠ φ 2 ∧ φ 4 ≠ invQ8 (φ 2) :=
    ⟨fun h => absurd (φ.injective h) (by decide),
     fun h => absurd (φ.injective (h.trans h3.symm)) (by decide)⟩
  refine ⟨h2, h4, hne, fun x => ?_⟩
  fin_cases x <;> simp [h0, h1, h3, h5, h6, h7, autQ8Fn]

private lemma autQ8_q_all (u' v' c : Fin 8)
    (hu' : u' = 2 ∨ u' = 3 ∨ u' = 4 ∨ u' = 5 ∨ u' = 6 ∨ u' = 7)
    (hv' : v' = 2 ∨ v' = 3 ∨ v' = 4 ∨ v' = 5 ∨ v' = 6 ∨ v' = 7)
    (hne' : v' ≠ u' ∧ v' ≠ invQ8 u')
    (hc' : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) :
    (autQ8Fn u' v' c = 2 ∨ autQ8Fn u' v' c = 3 ∨ autQ8Fn u' v' c = 4 ∨
     autQ8Fn u' v' c = 5 ∨ autQ8Fn u' v' c = 6 ∨ autQ8Fn u' v' c = 7) ∧ autQ8Fn u' v' c ≠ u' := by
  have hall : ∀ u' v' c : Fin 8,
      (u' = 2 ∨ u' = 3 ∨ u' = 4 ∨ u' = 5 ∨ u' = 6 ∨ u' = 7) →
      (v' = 2 ∨ v' = 3 ∨ v' = 4 ∨ v' = 5 ∨ v' = 6 ∨ v' = 7) →
      (v' ≠ u' ∧ v' ≠ invQ8 u') →
      (c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) →
      (autQ8Fn u' v' c = 2 ∨ autQ8Fn u' v' c = 3 ∨ autQ8Fn u' v' c = 4 ∨
       autQ8Fn u' v' c = 5 ∨ autQ8Fn u' v' c = 6 ∨ autQ8Fn u' v' c = 7) ∧ autQ8Fn u' v' c ≠ u' := by
    decide
  exact hall u' v' c hu' hv' hne' hc'

private lemma autQ8_q4_all (u' v' c : Fin 8)
    (hu' : u' = 2 ∨ u' = 3 ∨ u' = 4 ∨ u' = 5 ∨ u' = 6 ∨ u' = 7)
    (hv' : v' = 2 ∨ v' = 3 ∨ v' = 4 ∨ v' = 5 ∨ v' = 6 ∨ v' = 7)
    (hne' : v' ≠ u' ∧ v' ≠ invQ8 u')
    (hc' : c = 5 ∨ c = 6 ∨ c = 7) :
    (autQ8Fn u' v' c = 2 ∨ autQ8Fn u' v' c = 3 ∨ autQ8Fn u' v' c = 4 ∨
     autQ8Fn u' v' c = 5 ∨ autQ8Fn u' v' c = 6 ∨ autQ8Fn u' v' c = 7) ∧
    autQ8Fn u' v' c ≠ u' ∧ autQ8Fn u' v' c ≠ invQ8 u' ∧ autQ8Fn u' v' c ≠ v' := by
  have hall : ∀ u' v' c : Fin 8,
      2 ≤ u'.val → 2 ≤ v'.val → v' ≠ u' → v' ≠ invQ8 u' → 5 ≤ c.val →
      2 ≤ (autQ8Fn u' v' c).val ∧
      autQ8Fn u' v' c ≠ u' ∧ autQ8Fn u' v' c ≠ invQ8 u' ∧ autQ8Fn u' v' c ≠ v' := by
    decide
  have hu2 : 2 ≤ u'.val := by rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hv2 : 2 ≤ v'.val := by rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc5 : 5 ≤ c.val := by rcases hc' with rfl | rfl | rfl <;> decide
  obtain ⟨hge, h1, h2, h3⟩ := hall u' v' c hu2 hv2 hne'.1 hne'.2 hc5
  refine ⟨?_, h1, h2, h3⟩
  rcases fin8_cases (autQ8Fn u' v' c) with h | h | h | h | h | h | h | h <;>
    (try (rw [h] at hge; exact absurd hge (by decide))) <;> simp [h]

set_option maxHeartbeats 800000 in
private lemma exists_autCanon_and_unique (g : Group5) (hg : g ≠ .Z23) (e : Equiv.Perm (Fin 8)) :
    (∃ φ : Equiv.Perm (Fin 8), isAut g φ ∧ isAutCanon g (toR8 (φ.trans e)) = true ∧
      toR8 (φ.trans e) = canonAut g (toR8 e)) ∧
    (∀ φ : Equiv.Perm (Fin 8), isAut g φ → isAutCanon g (toR8 (φ.trans e)) = true →
      toR8 (φ.trans e) = canonAut g (toR8 e)) := by
  have hne_e : ∀ i j : Fin 8, i ≠ j → (e i).val ≠ (e j).val := fun i j hij h => hij (e.injective (Fin.ext h))
  cases g with
  | Z23 => exact absurd rfl hg
  | Z8 =>
    let a := minIdx4 (toR8 e) 1 3 5 7
    have ha_mem : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := minIdx4_mem _ 1 3 5 7
    have ha_le : (e a).val ≤ (e 1).val ∧ (e a).val ≤ (e 3).val ∧
        (e a).val ≤ (e 5).val ∧ (e a).val ≤ (e 7).val := by
      simpa only [toR8_get] using minIdx4_le (toR8 e) 1 3 5 7
    obtain ⟨hbij, hhom⟩ := autZ8_ok a ha_mem
    let φ0 : Equiv.Perm (Fin 8) := Equiv.ofBijective (autZ8Fn a) hbij
    have hφ0_aut : isAut .Z8 φ0 := hhom
    have hφ0_r8 : toR8 (φ0.trans e) = canonAut .Z8 (toR8 e) := by
      simp only [canonAut, applyFnR8, toR8_get]; rfl
    have hφ0_canon : isAutCanon .Z8 (toR8 (φ0.trans e)) = true := by
      simp only [isAutCanon, toR8, Equiv.trans_apply, φ0, Equiv.ofBijective_apply,
        Bool.and_eq_true, Nat.ble_eq]
      have h13 := hne_e 1 3 (by decide); have h15 := hne_e 1 5 (by decide); have h17 := hne_e 1 7 (by decide)
      have h35 := hne_e 3 5 (by decide); have h37 := hne_e 3 7 (by decide); have h57 := hne_e 5 7 (by decide)
      rcases ha_mem with ha | ha | ha | ha <;> rw [ha] at ha_le ⊢ <;>
        (have : autZ8Fn 1 1 = 1 := rfl; have : autZ8Fn 1 3 = 3 := rfl; have : autZ8Fn 1 5 = 5 := rfl; have : autZ8Fn 1 7 = 7 := rfl;
         have : autZ8Fn 3 1 = 3 := rfl; have : autZ8Fn 3 3 = 1 := rfl; have : autZ8Fn 3 5 = 7 := rfl; have : autZ8Fn 3 7 = 5 := rfl;
         have : autZ8Fn 5 1 = 5 := rfl; have : autZ8Fn 5 3 = 7 := rfl; have : autZ8Fn 5 5 = 1 := rfl; have : autZ8Fn 5 7 = 3 := rfl;
         have : autZ8Fn 7 1 = 7 := rfl; have : autZ8Fn 7 3 = 5 := rfl; have : autZ8Fn 7 5 = 3 := rfl; have : autZ8Fn 7 7 = 1 := rfl;
         try simp only [*]; omega)
    refine ⟨⟨φ0, hφ0_aut, hφ0_canon, hφ0_r8⟩, fun φ hφ hcan => ?_⟩
    obtain ⟨h1, hfn⟩ := eq_of_isAut_Z8 φ hφ
    simp only [isAutCanon, toR8, Equiv.trans_apply, Bool.and_eq_true, Nat.ble_eq] at hcan
    have hφ1_eq : φ 1 = a := by
      have hle_a : (e a).val ≤ (e (φ 1)).val := by
        rcases h1 with h | h | h | h <;> rw [h] <;> omega
      have hle_φ : (e (φ 1)).val ≤ (e a).val := by
        have h3 := hfn 3; have h5 := hfn 5; have h7 := hfn 7
        rcases h1 with h | h | h | h <;> rw [h] at h3 h5 h7 hcan ⊢ <;>
          rcases ha_mem with ha | ha | ha | ha <;> rw [ha] <;>
          (try omega) <;>
          (simp only [h3, h5, h7] at hcan;
           have : autZ8Fn 1 3 = 3 := rfl; have : autZ8Fn 1 5 = 5 := rfl; have : autZ8Fn 1 7 = 7 := rfl;
           have : autZ8Fn 3 3 = 1 := rfl; have : autZ8Fn 3 5 = 7 := rfl; have : autZ8Fn 3 7 = 5 := rfl;
           have : autZ8Fn 5 3 = 7 := rfl; have : autZ8Fn 5 5 = 1 := rfl; have : autZ8Fn 5 7 = 3 := rfl;
           have : autZ8Fn 7 3 = 5 := rfl; have : autZ8Fn 7 5 = 3 := rfl; have : autZ8Fn 7 7 = 1 := rfl;
           try simp only [*] at hcan; omega)
      exact e.injective (Fin.ext (by omega))
    rw [← hφ0_r8]; congr 1; ext x; simp only [Equiv.trans_apply, φ0, Equiv.ofBijective_apply]
    rw [hfn x, hφ1_eq]
  | Z42 =>
    let a := minIdx4 (toR8 e) 1 3 5 7
    let b := minIdx2 (toR8 e) 4 6
    have ha_mem : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := minIdx4_mem _ 1 3 5 7
    have hb_mem : b = 4 ∨ b = 6 := minIdx2_mem _ 4 6
    have ha_le : (e a).val ≤ (e 1).val ∧ (e a).val ≤ (e 3).val ∧
        (e a).val ≤ (e 5).val ∧ (e a).val ≤ (e 7).val := by
      simpa only [toR8_get] using minIdx4_le (toR8 e) 1 3 5 7
    have hb_le : (e b).val ≤ (e 4).val ∧ (e b).val ≤ (e 6).val := by
      simpa only [toR8_get] using minIdx2_le (toR8 e) 4 6
    obtain ⟨hbij, hhom⟩ := autZ42_ok a b ha_mem hb_mem
    let φ0 : Equiv.Perm (Fin 8) := Equiv.ofBijective (autZ42Fn a b) hbij
    have hφ0_aut : isAut .Z42 φ0 := hhom
    have hφ0_r8 : toR8 (φ0.trans e) = canonAut .Z42 (toR8 e) := by
      simp only [canonAut, applyFnR8, toR8_get]; rfl
    have hφ0_sets : ∀ (a' b' : Fin 8), (a' = 1 ∨ a' = 3 ∨ a' = 5 ∨ a' = 7) → (b' = 4 ∨ b' = 6) →
        autZ42Fn a' b' 1 = a' ∧
        (autZ42Fn a' b' 3 = 1 ∨ autZ42Fn a' b' 3 = 3 ∨ autZ42Fn a' b' 3 = 5 ∨ autZ42Fn a' b' 3 = 7) ∧ autZ42Fn a' b' 3 ≠ a' ∧
        (autZ42Fn a' b' 5 = 1 ∨ autZ42Fn a' b' 5 = 3 ∨ autZ42Fn a' b' 5 = 5 ∨ autZ42Fn a' b' 5 = 7) ∧ autZ42Fn a' b' 5 ≠ a' ∧
        (autZ42Fn a' b' 7 = 1 ∨ autZ42Fn a' b' 7 = 3 ∨ autZ42Fn a' b' 7 = 5 ∨ autZ42Fn a' b' 7 = 7) ∧ autZ42Fn a' b' 7 ≠ a' ∧
        autZ42Fn a' b' 4 = b' ∧ (autZ42Fn a' b' 6 = 4 ∨ autZ42Fn a' b' 6 = 6) ∧ autZ42Fn a' b' 6 ≠ b' := by
      intro a' b' ha' hb'; rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl <;> decide
    have hφ0_canon : isAutCanon .Z42 (toR8 (φ0.trans e)) = true := by
      simp only [isAutCanon, toR8, Equiv.trans_apply, φ0, Equiv.ofBijective_apply,
        Bool.and_eq_true, Nat.ble_eq]
      obtain ⟨h1e, h3m, h3n, h5m, h5n, h7m, h7n, h4e, h6m, h6n⟩ := hφ0_sets a b ha_mem hb_mem
      have hle_odd : ∀ x, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) → x ≠ a → (e a).val + 1 ≤ (e x).val := by
        intro x hx hxa; have := hne_e a x hxa.symm; rcases hx with rfl | rfl | rfl | rfl <;> omega
      have hle_ev : ∀ x, (x = 4 ∨ x = 6) → x ≠ b → (e b).val + 1 ≤ (e x).val := by
        intro x hx hxb; have := hne_e b x hxb.symm; rcases hx with rfl | rfl <;> omega
      rw [h1e, h4e]
      exact ⟨⟨⟨hle_odd _ h3m h3n, hle_odd _ h5m h5n⟩, hle_odd _ h7m h7n⟩, hle_ev _ h6m h6n⟩
    refine ⟨⟨φ0, hφ0_aut, hφ0_canon, hφ0_r8⟩, fun φ hφ hcan => ?_⟩
    obtain ⟨h1, h4, hfn⟩ := eq_of_isAut_Z42 φ hφ
    simp only [isAutCanon, toR8, Equiv.trans_apply, Bool.and_eq_true, Nat.ble_eq] at hcan
    have hsurj_odd : ∀ (a' b' x : Fin 8), (a' = 1 ∨ a' = 3 ∨ a' = 5 ∨ a' = 7) → (b' = 4 ∨ b' = 6) →
        (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) →
        x = autZ42Fn a' b' 1 ∨ x = autZ42Fn a' b' 3 ∨ x = autZ42Fn a' b' 5 ∨ x = autZ42Fn a' b' 7 := by
      intro a' b' x ha' hb' hx
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;> decide
    have hsurj_ev : ∀ (a' b' x : Fin 8), (a' = 1 ∨ a' = 3 ∨ a' = 5 ∨ a' = 7) → (b' = 4 ∨ b' = 6) →
        (x = 4 ∨ x = 6) → x = autZ42Fn a' b' 4 ∨ x = autZ42Fn a' b' 6 := by
      intro a' b' x ha' hb' hx
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hx with rfl | rfl <;> decide
    have hφ1_eq : φ 1 = a := by
      have hle_a : (e a).val ≤ (e (φ 1)).val := by rcases h1 with h | h | h | h <;> rw [h] <;> omega
      have hle_φ : (e (φ 1)).val ≤ (e a).val := by
        rcases hsurj_odd (φ 1) (φ 4) a h1 h4 ha_mem with h | h | h | h <;>
          (rw [← hfn] at h; rw [h]; try omega)
      exact e.injective (Fin.ext (by omega))
    have hφ4_eq : φ 4 = b := by
      have hle_b : (e b).val ≤ (e (φ 4)).val := by rcases h4 with h | h <;> rw [h] <;> omega
      have hle_φ : (e (φ 4)).val ≤ (e b).val := by
        rcases hsurj_ev (φ 1) (φ 4) b h1 h4 hb_mem with h | h <;>
          (rw [← hfn] at h; rw [h]; try omega)
      exact e.injective (Fin.ext (by omega))
    rw [← hφ0_r8]; congr 1; ext x; simp only [Equiv.trans_apply, φ0, Equiv.ofBijective_apply]
    rw [hfn x, hφ1_eq, hφ4_eq]
  | D4 =>
    let a := minIdx2 (toR8 e) 1 3
    let b := minIdx4 (toR8 e) 4 5 6 7
    have ha_mem : a = 1 ∨ a = 3 := minIdx2_mem _ 1 3
    have hb_mem : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := minIdx4_mem _ 4 5 6 7
    have ha_le : (e a).val ≤ (e 1).val ∧ (e a).val ≤ (e 3).val := by
      simpa only [toR8_get] using minIdx2_le (toR8 e) 1 3
    have hb_le : (e b).val ≤ (e 4).val ∧ (e b).val ≤ (e 5).val ∧
        (e b).val ≤ (e 6).val ∧ (e b).val ≤ (e 7).val := by
      simpa only [toR8_get] using minIdx4_le (toR8 e) 4 5 6 7
    obtain ⟨hbij, hhom⟩ := autD4_ok a b ha_mem hb_mem
    let φ0 : Equiv.Perm (Fin 8) := Equiv.ofBijective (autD4Fn a b) hbij
    have hφ0_aut : isAut .D4 φ0 := hhom
    have hφ0_r8 : toR8 (φ0.trans e) = canonAut .D4 (toR8 e) := by
      simp only [canonAut, applyFnR8, toR8_get]; rfl
    have hφ0_sets : ∀ (a' b' : Fin 8), (a' = 1 ∨ a' = 3) → (b' = 4 ∨ b' = 5 ∨ b' = 6 ∨ b' = 7) →
        autD4Fn a' b' 1 = a' ∧ (autD4Fn a' b' 3 = 1 ∨ autD4Fn a' b' 3 = 3) ∧ autD4Fn a' b' 3 ≠ a' ∧
        autD4Fn a' b' 4 = b' ∧
        (autD4Fn a' b' 5 = 4 ∨ autD4Fn a' b' 5 = 5 ∨ autD4Fn a' b' 5 = 6 ∨ autD4Fn a' b' 5 = 7) ∧ autD4Fn a' b' 5 ≠ b' ∧
        (autD4Fn a' b' 6 = 4 ∨ autD4Fn a' b' 6 = 5 ∨ autD4Fn a' b' 6 = 6 ∨ autD4Fn a' b' 6 = 7) ∧ autD4Fn a' b' 6 ≠ b' ∧
        (autD4Fn a' b' 7 = 4 ∨ autD4Fn a' b' 7 = 5 ∨ autD4Fn a' b' 7 = 6 ∨ autD4Fn a' b' 7 = 7) ∧ autD4Fn a' b' 7 ≠ b' := by
      intro a' b' ha' hb'; rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;> decide
    have hφ0_canon : isAutCanon .D4 (toR8 (φ0.trans e)) = true := by
      simp only [isAutCanon, toR8, Equiv.trans_apply, φ0, Equiv.ofBijective_apply,
        Bool.and_eq_true, Nat.ble_eq]
      obtain ⟨h1e, h3m, h3n, h4e, h5m, h5n, h6m, h6n, h7m, h7n⟩ := hφ0_sets a b ha_mem hb_mem
      have hle_r : ∀ x, (x = 1 ∨ x = 3) → x ≠ a → (e a).val + 1 ≤ (e x).val := by
        intro x hx hxa; have := hne_e a x hxa.symm; rcases hx with rfl | rfl <;> omega
      have hle_s : ∀ x, (x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) → x ≠ b → (e b).val + 1 ≤ (e x).val := by
        intro x hx hxb; have := hne_e b x hxb.symm; rcases hx with rfl | rfl | rfl | rfl <;> omega
      rw [h1e, h4e]
      exact ⟨⟨⟨hle_r _ h3m h3n, hle_s _ h5m h5n⟩, hle_s _ h6m h6n⟩, hle_s _ h7m h7n⟩
    refine ⟨⟨φ0, hφ0_aut, hφ0_canon, hφ0_r8⟩, fun φ hφ hcan => ?_⟩
    obtain ⟨h1, h4, hfn⟩ := eq_of_isAut_D4 φ hφ
    simp only [isAutCanon, toR8, Equiv.trans_apply, Bool.and_eq_true, Nat.ble_eq] at hcan
    have hsurj_r : ∀ (a' b' x : Fin 8), (a' = 1 ∨ a' = 3) → (b' = 4 ∨ b' = 5 ∨ b' = 6 ∨ b' = 7) →
        (x = 1 ∨ x = 3) → x = autD4Fn a' b' 1 ∨ x = autD4Fn a' b' 3 := by
      intro a' b' x ha' hb' hx
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide
    have hsurj_s : ∀ (a' b' x : Fin 8), (a' = 1 ∨ a' = 3) → (b' = 4 ∨ b' = 5 ∨ b' = 6 ∨ b' = 7) →
        (x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) →
        x = autD4Fn a' b' 4 ∨ x = autD4Fn a' b' 5 ∨ x = autD4Fn a' b' 6 ∨ x = autD4Fn a' b' 7 := by
      intro a' b' x ha' hb' hx
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;> decide
    have hφ1_eq : φ 1 = a := by
      have hle_a : (e a).val ≤ (e (φ 1)).val := by rcases h1 with h | h <;> rw [h] <;> omega
      have hle_φ : (e (φ 1)).val ≤ (e a).val := by
        rcases hsurj_r (φ 1) (φ 4) a h1 h4 ha_mem with h | h <;> (rw [← hfn] at h; rw [h]; try omega)
      exact e.injective (Fin.ext (by omega))
    have hφ4_eq : φ 4 = b := by
      have hle_b : (e b).val ≤ (e (φ 4)).val := by rcases h4 with h | h | h | h <;> rw [h] <;> omega
      have hle_φ : (e (φ 4)).val ≤ (e b).val := by
        rcases hsurj_s (φ 1) (φ 4) b h1 h4 hb_mem with h | h | h | h <;> (rw [← hfn] at h; rw [h]; try omega)
      exact e.injective (Fin.ext (by omega))
    rw [← hφ0_r8]; congr 1; ext x; simp only [Equiv.trans_apply, φ0, Equiv.ofBijective_apply]
    rw [hfn x, hφ1_eq, hφ4_eq]
  | Q8 =>
    let u := minIdx6 (toR8 e)
    let v := minIdx4OfQ8 (toR8 e) u
    have hu_mem : u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := minIdx6_mem _
    have hu_le : (e u).val ≤ (e 2).val ∧ (e u).val ≤ (e 3).val ∧ (e u).val ≤ (e 4).val ∧
        (e u).val ≤ (e 5).val ∧ (e u).val ≤ (e 6).val ∧ (e u).val ≤ (e 7).val := by
      simpa only [toR8_get] using minIdx6_le (toR8 e)
    have hv_props : (v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) ∧ (v ≠ u ∧ v ≠ invQ8 u) ∧
        (∀ c : Fin 8, (c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) → c ≠ u → c ≠ invQ8 u → (e v).val ≤ (e c).val) := by
      have h4567m := minIdx4_mem (toR8 e) 4 5 6 7
      have h4567l := minIdx4_le (toR8 e) 4 5 6 7
      have h2367m := minIdx4_mem (toR8 e) 2 3 6 7
      have h2367l := minIdx4_le (toR8 e) 2 3 6 7
      have h2345m := minIdx4_mem (toR8 e) 2 3 4 5
      have h2345l := minIdx4_le (toR8 e) 2 3 4 5
      simp only [toR8_get] at h4567l h2367l h2345l
      have hm2 : minIdx4OfQ8 (toR8 e) 2 = minIdx4 (toR8 e) 4 5 6 7 := rfl
      have hm3 : minIdx4OfQ8 (toR8 e) 3 = minIdx4 (toR8 e) 4 5 6 7 := rfl
      have hm4 : minIdx4OfQ8 (toR8 e) 4 = minIdx4 (toR8 e) 2 3 6 7 := rfl
      have hm5 : minIdx4OfQ8 (toR8 e) 5 = minIdx4 (toR8 e) 2 3 6 7 := rfl
      have hm6 : minIdx4OfQ8 (toR8 e) 6 = minIdx4 (toR8 e) 2 3 4 5 := rfl
      have hm7 : minIdx4OfQ8 (toR8 e) 7 = minIdx4 (toR8 e) 2 3 4 5 := rfl
      have hi2 : invQ8 2 = 3 := rfl
      have hi3 : invQ8 3 = 2 := rfl
      have hi4 : invQ8 4 = 5 := rfl
      have hi5 : invQ8 5 = 4 := rfl
      have hi6 : invQ8 6 = 7 := rfl
      have hi7 : invQ8 7 = 6 := rfl
      rcases hu_mem with hu | hu | hu | hu | hu | hu <;>
        (dsimp only [v]; rw [hu];
         simp only [hm2, hm3, hm4, hm5, hm6, hm7, hi2, hi3, hi4, hi5, hi6, hi7];
         refine ⟨?_, ?_, fun c hc hcu hciu => ?_⟩)
      · rcases h4567m with h | h | h | h <;> simp [h]
      · rcases h4567m with h | h | h | h <;> simp [h]
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hcu | exact absurd rfl hciu | omega
      · rcases h4567m with h | h | h | h <;> simp [h]
      · rcases h4567m with h | h | h | h <;> simp [h]
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hcu | exact absurd rfl hciu | omega
      · rcases h2367m with h | h | h | h <;> simp [h]
      · rcases h2367m with h | h | h | h <;> simp [h]
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hcu | exact absurd rfl hciu | omega
      · rcases h2367m with h | h | h | h <;> simp [h]
      · rcases h2367m with h | h | h | h <;> simp [h]
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hcu | exact absurd rfl hciu | omega
      · rcases h2345m with h | h | h | h <;> simp [h]
      · rcases h2345m with h | h | h | h <;> simp [h]
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hcu | exact absurd rfl hciu | omega
      · rcases h2345m with h | h | h | h <;> simp [h]
      · rcases h2345m with h | h | h | h <;> simp [h]
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hcu | exact absurd rfl hciu | omega
    obtain ⟨hv_mem, hv_ne, hv_le⟩ := hv_props
    obtain ⟨hbij, hhom⟩ := autQ8_ok u v hu_mem hv_mem hv_ne
    let φ0 : Equiv.Perm (Fin 8) := Equiv.ofBijective (autQ8Fn u v) hbij
    have hφ0_aut : isAut .Q8 φ0 := hhom
    have hφ0_r8 : toR8 (φ0.trans e) = canonAut .Q8 (toR8 e) := by
      simp only [canonAut, applyFnR8, toR8_get]
      simp only [toR8, Equiv.trans_apply, φ0, Equiv.ofBijective_apply]; rfl
    have hq_all := autQ8_q_all
    have hq4_all := autQ8_q4_all
    have hφ0_canon : isAutCanon .Q8 (toR8 (φ0.trans e)) = true := by
      simp only [isAutCanon, toR8, Equiv.trans_apply, φ0, Equiv.ofBijective_apply,
        Bool.and_eq_true, Nat.ble_eq]
      have h2_le : ∀ x : Fin 8, (x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) → (e u).val ≤ (e x).val := by
        intro x hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hu_lt : ∀ c : Fin 8, c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 →
          (e (autQ8Fn u v 2)).val + 1 ≤ (e (autQ8Fn u v c)).val := fun c hc => by
        obtain ⟨hm, hn⟩ := hq_all u v c hu_mem hv_mem hv_ne hc
        have hle := h2_le (autQ8Fn u v c) hm
        have hne' := hne_e u (autQ8Fn u v c) hn.symm
        change (e u).val + 1 ≤ (e (autQ8Fn u v c)).val; omega
      have hv_lt : ∀ c : Fin 8, c = 5 ∨ c = 6 ∨ c = 7 →
          (e (autQ8Fn u v 4)).val + 1 ≤ (e (autQ8Fn u v c)).val := fun c hc => by
        obtain ⟨hm, hnu, hniu, hnv⟩ := hq4_all u v c hu_mem hv_mem hv_ne hc
        have hle := hv_le (autQ8Fn u v c) hm hnu hniu
        have hne' := hne_e v (autQ8Fn u v c) hnv.symm
        change (e v).val + 1 ≤ (e (autQ8Fn u v c)).val; omega
      exact ⟨⟨⟨⟨⟨⟨⟨hu_lt 3 (Or.inl rfl), hu_lt 4 (Or.inr (Or.inl rfl))⟩,
        hu_lt 5 (Or.inr (Or.inr (Or.inl rfl)))⟩,
        hu_lt 6 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
        hu_lt 7 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩,
        hv_lt 5 (Or.inl rfl)⟩,
        hv_lt 6 (Or.inr (Or.inl rfl))⟩,
        hv_lt 7 (Or.inr (Or.inr rfl))⟩
    refine ⟨⟨φ0, hφ0_aut, hφ0_canon, hφ0_r8⟩, fun φ hφ hcan => ?_⟩
    obtain ⟨h2, h4, hne24, hfn⟩ := eq_of_isAut_Q8 φ hφ
    simp only [isAutCanon, toR8, Equiv.trans_apply, Bool.and_eq_true, Nat.ble_eq] at hcan
    have hsurj6 : ∀ (u' v' x : Fin 8),
        (u' = 2 ∨ u' = 3 ∨ u' = 4 ∨ u' = 5 ∨ u' = 6 ∨ u' = 7) →
        (v' = 2 ∨ v' = 3 ∨ v' = 4 ∨ v' = 5 ∨ v' = 6 ∨ v' = 7) →
        (v' ≠ u' ∧ v' ≠ invQ8 u') →
        (x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) →
        x = autQ8Fn u' v' 2 ∨ x = autQ8Fn u' v' 3 ∨ x = autQ8Fn u' v' 4 ∨
        x = autQ8Fn u' v' 5 ∨ x = autQ8Fn u' v' 6 ∨ x = autQ8Fn u' v' 7 := by
      decide
    have hsurj4 : ∀ (u' v' x : Fin 8),
        (u' = 2 ∨ u' = 3 ∨ u' = 4 ∨ u' = 5 ∨ u' = 6 ∨ u' = 7) →
        (v' = 2 ∨ v' = 3 ∨ v' = 4 ∨ v' = 5 ∨ v' = 6 ∨ v' = 7) →
        (v' ≠ u' ∧ v' ≠ invQ8 u') →
        (x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) →
        x ≠ u' → x ≠ invQ8 u' →
        x = autQ8Fn u' v' 4 ∨ x = autQ8Fn u' v' 5 ∨ x = autQ8Fn u' v' 6 ∨ x = autQ8Fn u' v' 7 := by
      decide
    have hφ2_eq : φ 2 = u := by
      have hle_u : (e u).val ≤ (e (φ 2)).val := by rcases h2 with h | h | h | h | h | h <;> rw [h] <;> omega
      have hle_φ : (e (φ 2)).val ≤ (e u).val := by
        rcases hsurj6 (φ 2) (φ 4) u h2 h4 hne24 hu_mem with h | h | h | h | h | h <;>
          (rw [← hfn] at h; rw [h]; try omega)
      exact e.injective (Fin.ext (by omega))
    have hφ4_eq : φ 4 = v := by
      have hle_v : (e v).val ≤ (e (φ 4)).val := hv_le (φ 4) h4 (hφ2_eq ▸ hne24.1) (hφ2_eq ▸ hne24.2)
      have hle_φ : (e (φ 4)).val ≤ (e v).val := by
        rcases hsurj4 (φ 2) (φ 4) v h2 h4 hne24 hv_mem (hφ2_eq.symm ▸ hv_ne.1) (hφ2_eq.symm ▸ hv_ne.2) with h | h | h | h <;>
          (rw [← hfn] at h; rw [h]; try omega)
      exact e.injective (Fin.ext (by omega))
    rw [← hφ0_r8]; congr 1; ext x; simp only [Equiv.trans_apply, φ0, Equiv.ofBijective_apply]
    rw [hfn x, hφ2_eq, hφ4_eq]

-- Z23 canonicalization via GL(3,2)
private def autZ23Fn (u v w x : Fin 8) : Fin 8 :=
  let a := if x.val &&& 1 ≠ 0 then u else 0
  let b := if x.val &&& 2 ≠ 0 then v else 0
  let c := if x.val &&& 4 ≠ 0 then w else 0
  mulZ23 (mulZ23 a b) c

private lemma autZ23_ok (u v w : Fin 8)
    (hu : u ≠ 0) (hv0 : v ≠ 0) (hvu : v ≠ u)
    (hw0 : w ≠ 0) (hwu : w ≠ u) (hwv : w ≠ v) (hwuv : w ≠ mulZ23 u v) :
    Function.Bijective (autZ23Fn u v w) ∧
    ∀ x y, autZ23Fn u v w (mulZ23 x y) = mulZ23 (autZ23Fn u v w x) (autZ23Fn u v w y) := by
  have hall : ∀ u v w : Fin 8,
      (u ≠ 0 ∧ v ≠ 0 ∧ v ≠ u ∧ w ≠ 0 ∧ w ≠ u ∧ w ≠ v ∧ w ≠ mulZ23 u v) →
      (Function.Bijective (autZ23Fn u v w) ∧
       ∀ x y, autZ23Fn u v w (mulZ23 x y) = mulZ23 (autZ23Fn u v w x) (autZ23Fn u v w y)) := by
    decide
  exact hall u v w ⟨hu, hv0, hvu, hw0, hwu, hwv, hwuv⟩

private lemma autZ23Fn_1 (u v w : Fin 8) : autZ23Fn u v w 1 = u := by revert u v w; decide
private lemma autZ23Fn_2 (u v w : Fin 8) : autZ23Fn u v w 2 = v := by revert u v w; decide
private lemma autZ23Fn_3 (u v w : Fin 8) : autZ23Fn u v w 3 = mulZ23 u v := by revert u v w; decide
private lemma autZ23Fn_4 (u v w : Fin 8) : autZ23Fn u v w 4 = w := by revert u v w; decide

private lemma exists_canon_Z23 (e : Equiv.Perm (Fin 8)) (h0 : e 0 = 0) :
    ∃ e' : Equiv.Perm (Fin 8), e' 0 = 0 ∧ isCanon .Z23 (toR8 e') = true ∧
      crossCount (fun i j => e (mulZ23 i j)) = crossCount (fun i j => e' (mulZ23 i j)) := by
  let u := e.symm 1
  let v := e.symm 2
  have hu : u ≠ 0 := fun h => by have := congrArg e h; simp [u, h0] at this
  have hv0 : v ≠ 0 := fun h => by have := congrArg e h; simp [v, h0] at this
  have hvu : v ≠ u := fun h => by have := congrArg e h; simp [u, v] at this
  by_cases h3 : e.symm 3 = mulZ23 u v
  · let w := e.symm 4
    have hw0 : w ≠ 0 := fun h => by have := congrArg e h; simp [w, h0] at this
    have hwu : w ≠ u := fun h => by have := congrArg e h; simp [u, w] at this
    have hwv : w ≠ v := fun h => by have := congrArg e h; simp [v, w] at this
    have hwuv : w ≠ mulZ23 u v := fun h => by rw [← h3] at h; have := congrArg e h; simp [w] at this
    obtain ⟨hbij, hhom⟩ := autZ23_ok u v w hu hv0 hvu hw0 hwu hwv hwuv
    let φ : Equiv.Perm (Fin 8) := Equiv.ofBijective (autZ23Fn u v w) hbij
    refine ⟨φ.trans e, ?_, ?_, (crossCount_aut .Z23 e φ hhom).symm⟩
    · simp [φ, autZ23Fn, mulZ23, h0]
    · simp only [isCanon, isAutCanon, toR8, Equiv.trans_apply, φ, Equiv.ofBijective_apply]
      rw [autZ23Fn_1, autZ23Fn_2, autZ23Fn_3, autZ23Fn_4, ← h3]; simp [u, v, w]
  · let w := e.symm 3
    have hw0 : w ≠ 0 := fun h => by have := congrArg e h; simp [w, h0] at this
    have hwu : w ≠ u := fun h => by have := congrArg e h; simp [u, w] at this
    have hwv : w ≠ v := fun h => by have := congrArg e h; simp [v, w] at this
    obtain ⟨hbij, hhom⟩ := autZ23_ok u v w hu hv0 hvu hw0 hwu hwv h3
    let φ : Equiv.Perm (Fin 8) := Equiv.ofBijective (autZ23Fn u v w) hbij
    refine ⟨φ.trans e, ?_, ?_, (crossCount_aut .Z23 e φ hhom).symm⟩
    · simp [φ, autZ23Fn, mulZ23, h0]
    · simp only [isCanon, isAutCanon, toR8, Equiv.trans_apply, φ, Equiv.ofBijective_apply]
      rw [autZ23Fn_1, autZ23Fn_2, autZ23Fn_4]; simp [u, v, w]

-- Unified canonicalization theorem for ALL 5 groups!
private lemma exists_canon (g : Group5) (e : Equiv.Perm (Fin 8)) :
    ∃ e' : Equiv.Perm (Fin 8), e' 0 = 0 ∧ isCanon g (toR8 e') = true ∧
      crossCount (fun i j => e (g.mul i j)) = crossCount (fun i j => e' (g.mul i j)) := by
  let e0 := (leftMul g (e.symm 0)).trans e
  have he0_0 : e0 0 = 0 := by simp [e0, leftMul, g_mul_zero]
  have he0_cc : crossCount (fun i j => e0 (g.mul i j)) = crossCount (fun i j => e (g.mul i j)) :=
    crossCount_shift g e (e.symm 0)
  by_cases hg : g = .Z23
  · subst hg
    obtain ⟨e', h0, hc, hcc⟩ := exists_canon_Z23 e0 he0_0
    exact ⟨e', h0, hc, he0_cc.symm.trans hcc⟩
  · obtain ⟨⟨φ1, hφ1_aut, hφ1_can, _⟩, _⟩ := exists_autCanon_and_unique g hg e0
    let e1 := φ1.trans e0
    have he1_0 : e1 0 = 0 := by simp [e1, isAut_zero hφ1_aut, he0_0]
    have he1_cc : crossCount (fun i j => e1 (g.mul i j)) = crossCount (fun i j => e (g.mul i j)) :=
      (crossCount_aut g e0 φ1 hφ1_aut).trans he0_cc
    let r1 := revInvShiftPerm g e1
    obtain ⟨⟨φ2, hφ2_aut, hφ2_can, hφ2_eq⟩, _⟩ := exists_autCanon_and_unique g hg r1
    let e2 := φ2.trans r1
    have he2_0 : e2 0 = 0 := by simp [e2, isAut_zero hφ2_aut, r1, revInvShiftPerm_zero]
    have he2_cc : crossCount (fun i j => e2 (g.mul i j)) = crossCount (fun i j => e (g.mul i j)) := by
      rw [crossCount_aut g r1 φ2 hφ2_aut, crossCount_revInvShiftPerm g e1, he1_cc]
    have hback : toR8 e1 = canonAut g (revInvShiftR8 g (toR8 e2)) := by
      rw [← toR8_revInvShiftPerm]
      have hr2 : revInvShiftPerm g e2 = (φ2.trans (conjAut g (g.inv (e1.symm 7)))).trans e1 := by
        dsimp [e2, r1]
        rw [revInvShiftPerm_comm_aut g _ φ2 hφ2_aut, revInvShiftPerm_invol g e1 he1_0]
        ext x; simp
      let ψ := (φ2.trans (conjAut g (g.inv (e1.symm 7)))).symm
      have hψ_aut : isAut g ψ := isAut_symm (isAut_trans hφ2_aut (isAut_conjAut g _))
      have he1_eq : ψ.trans (revInvShiftPerm g e2) = e1 := by
        rw [hr2]; ext x; simp [ψ]
      rw [← he1_eq]
      exact (exists_autCanon_and_unique g hg (revInvShiftPerm g e2)).2 ψ hψ_aut (he1_eq.symm ▸ hφ1_can)
    have hfwd : toR8 e2 = canonAut g (revInvShiftR8 g (toR8 e1)) := by
      rw [← toR8_revInvShiftPerm]; exact hφ2_eq
    have hisCanon_def : ∀ r : R8 ℕ, isCanon g r =
        (isAutCanon g r && Nat.ble (lexKey r) (lexKey (canonAut g (revInvShiftR8 g r)))) := by
      intro r; cases g <;> first | exact absurd rfl hg | rfl
    rcases Nat.le_total (lexKey (toR8 e1)) (lexKey (toR8 e2)) with hle | hle
    · refine ⟨e1, he1_0, ?_, he1_cc.symm⟩
      rw [hisCanon_def, hφ1_can, ← hfwd, Bool.true_and, Nat.ble_eq]; exact hle
    · refine ⟨e2, he2_0, ?_, he2_cc.symm⟩
      rw [hisCanon_def, hφ2_can, ← hback, Bool.true_and, Nat.ble_eq]; exact hle

-- Programmatic permutation enumerator for batched decide +kernel
private def allPerms7 (p : R8 ℕ → Bool) (l1 l2 l3 : List ℕ) : Bool :=
  let all7 : List ℕ := [1, 2, 3, 4, 5, 6, 7]
  l1.all fun v1 =>
  l2.all fun v2 => if Nat.beq v2 v1 then true else
  l3.all fun v3 => if Nat.beq v3 v1 || Nat.beq v3 v2 then true else
  all7.all fun v4 => if Nat.beq v4 v1 || Nat.beq v4 v2 || Nat.beq v4 v3 then true else
  all7.all fun v5 => if Nat.beq v5 v1 || Nat.beq v5 v2 || Nat.beq v5 v3 || Nat.beq v5 v4 then true else
  all7.all fun v6 => if Nat.beq v6 v1 || Nat.beq v6 v2 || Nat.beq v6 v3 || Nat.beq v6 v4 || Nat.beq v6 v5 then true else
  all7.all fun v7 => if Nat.beq v7 v1 || Nat.beq v7 v2 || Nat.beq v7 v3 || Nat.beq v7 v4 || Nat.beq v7 v5 || Nat.beq v7 v6 then true else
  p ⟨0, v1, v2, v3, v4, v5, v6, v7⟩

private lemma allPerms7_sound (p : R8 ℕ → Bool) (l1 l2 l3 : List ℕ)
    (hall : allPerms7 p l1 l2 l3 = true) (e : Equiv.Perm (Fin 8)) (h0 : e 0 = 0)
    (h1 : (e 1).val ∈ l1) (h2 : (e 2).val ∈ l2) (h3 : (e 3).val ∈ l3) :
    p (toR8 e) = true := by
  have hmem : ∀ i : Fin 8, i ≠ 0 → (e i).val ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) := fun i hi => by
    have hne : (e i).val ≠ 0 := fun h => hi (e.injective ((Fin.ext h).trans h0.symm))
    have hlt := (e i).isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hne : ∀ i j : Fin 8, i ≠ j → Nat.beq (e i).val (e j).val = false := fun i j hij =>
    (beq_eq_false_iff _ _).mpr (fun h => hij (e.injective (Fin.ext h)))
  unfold allPerms7 at hall
  have s1 := List.all_eq_true.mp hall (e 1).val h1
  have s2 := List.all_eq_true.mp s1 (e 2).val h2
  rw [hne 2 1 (by decide)] at s2; simp only [Bool.false_eq_true, ↓reduceIte] at s2
  have s3 := List.all_eq_true.mp s2 (e 3).val h3
  rw [hne 3 1 (by decide), hne 3 2 (by decide)] at s3; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at s3
  have s4 := List.all_eq_true.mp s3 (e 4).val (hmem 4 (by decide))
  rw [hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide)] at s4
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at s4
  have s5 := List.all_eq_true.mp s4 (e 5).val (hmem 5 (by decide))
  rw [hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide), hne 5 4 (by decide)] at s5
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at s5
  have s6 := List.all_eq_true.mp s5 (e 6).val (hmem 6 (by decide))
  rw [hne 6 1 (by decide), hne 6 2 (by decide), hne 6 3 (by decide), hne 6 4 (by decide), hne 6 5 (by decide)] at s6
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at s6
  have s7 := List.all_eq_true.mp s6 (e 7).val (hmem 7 (by decide))
  rw [hne 7 1 (by decide), hne 7 2 (by decide), hne 7 3 (by decide), hne 7 4 (by decide),
      hne 7 5 (by decide), hne 7 6 (by decide)] at s7
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at s7
  have h0val : (e 0).val = 0 := by rw [h0]; rfl
  simpa [toR8, h0val] using s7

private def checkCanon (g : Group5) (r : R8 ℕ) : Bool :=
  if isCanon g r then checkPerm g r else true

-- 31 small parallel kernel batches (≤ 67 canonical reps / ≤ 20k DFS nodes each)
private theorem chk_z23 : allPerms7 (checkCanon .Z23) [1] [2] [3,4,5,6,7] = true := by decide +kernel

private theorem chk_q8_1 : allPerms7 (checkCanon .Q8) [1,2] [1,2,3,4,5,6,7] [1,2,3,4,5,6,7] = true := match chk_z23 with | _ => (by decide +kernel)
private theorem chk_q8_2 : allPerms7 (checkCanon .Q8) [3,4,5,6,7] [1,2,3,4,5,6,7] [1,2,3,4,5,6,7] = true := match chk_q8_1 with | _ => (by decide +kernel)

private theorem chk_d4_1a : allPerms7 (checkCanon .D4) [1] [2,3] [1,2,3,4,5,6,7] = true := match chk_q8_2 with | _ => (by decide +kernel)
private theorem chk_d4_1b : allPerms7 (checkCanon .D4) [1] [4,5] [1,2,3,4,5,6,7] = true := match chk_d4_1a with | _ => (by decide +kernel)
private theorem chk_d4_1c : allPerms7 (checkCanon .D4) [1] [6,7] [1,2,3,4,5,6,7] = true := match chk_d4_1b with | _ => (by decide +kernel)
private theorem chk_d4_2a : allPerms7 (checkCanon .D4) [2] [1,3,4] [1,2,3,4,5,6,7] = true := match chk_d4_1c with | _ => (by decide +kernel)
private theorem chk_d4_2b : allPerms7 (checkCanon .D4) [2] [5,6,7] [1,2,3,4,5,6,7] = true := match chk_d4_2a with | _ => (by decide +kernel)
private theorem chk_d4_3 : allPerms7 (checkCanon .D4) [3] [1,2,3,4,5,6,7] [1,2,3,4,5,6,7] = true := match chk_d4_2b with | _ => (by decide +kernel)
private theorem chk_d4_4 : allPerms7 (checkCanon .D4) [4,5,6,7] [1,2,3,4,5,6,7] [1,2,3,4,5,6,7] = true := match chk_d4_3 with | _ => (by decide +kernel)

private theorem chk_z42_12 : allPerms7 (checkCanon .Z42) [1] [2] [1,2,3,4,5,6,7] = true := match chk_d4_4 with | _ => (by decide +kernel)
private theorem chk_z42_13 : allPerms7 (checkCanon .Z42) [1] [3] [1,2,3,4,5,6,7] = true := match chk_z42_12 with | _ => (by decide +kernel)
private theorem chk_z42_14 : allPerms7 (checkCanon .Z42) [1] [4] [1,2,3,4,5,6,7] = true := match chk_z42_13 with | _ => (by decide +kernel)
private theorem chk_z42_15 : allPerms7 (checkCanon .Z42) [1] [5] [1,2,3,4,5,6,7] = true := match chk_z42_14 with | _ => (by decide +kernel)
private theorem chk_z42_16 : allPerms7 (checkCanon .Z42) [1] [6] [1,2,3,4,5,6,7] = true := match chk_z42_15 with | _ => (by decide +kernel)
private theorem chk_z42_17 : allPerms7 (checkCanon .Z42) [1] [7] [1,2,3,4,5,6,7] = true := match chk_z42_16 with | _ => (by decide +kernel)
private theorem chk_z42_2 : allPerms7 (checkCanon .Z42) [2] [1,2,3,4,5,6,7] [1,2,3,4,5,6,7] = true := match chk_z42_17 with | _ => (by decide +kernel)
private theorem chk_z42_3 : allPerms7 (checkCanon .Z42) [3,4,5,6,7] [1,2,3,4,5,6,7] [1,2,3,4,5,6,7] = true := match chk_z42_2 with | _ => (by decide +kernel)

private theorem chk_z8_12a : allPerms7 (checkCanon .Z8) [1] [2] [3,4,5] = true := match chk_z42_3 with | _ => (by decide +kernel)
private theorem chk_z8_12b : allPerms7 (checkCanon .Z8) [1] [2] [6,7] = true := match chk_z8_12a with | _ => (by decide +kernel)
private theorem chk_z8_13a : allPerms7 (checkCanon .Z8) [1] [3] [2,4,5] = true := match chk_z8_12b with | _ => (by decide +kernel)
private theorem chk_z8_13b : allPerms7 (checkCanon .Z8) [1] [3] [6,7] = true := match chk_z8_13a with | _ => (by decide +kernel)
private theorem chk_z8_14a : allPerms7 (checkCanon .Z8) [1] [4] [2,3,5] = true := match chk_z8_13b with | _ => (by decide +kernel)
private theorem chk_z8_14b : allPerms7 (checkCanon .Z8) [1] [4] [6,7] = true := match chk_z8_14a with | _ => (by decide +kernel)
private theorem chk_z8_15a : allPerms7 (checkCanon .Z8) [1] [5] [2,3,4] = true := match chk_z8_14b with | _ => (by decide +kernel)
private theorem chk_z8_15b : allPerms7 (checkCanon .Z8) [1] [5] [6,7] = true := match chk_z8_15a with | _ => (by decide +kernel)
private theorem chk_z8_16 : allPerms7 (checkCanon .Z8) [1] [6] [1,2,3,4,5,6,7] = true := match chk_z8_15b with | _ => (by decide +kernel)
private theorem chk_z8_17 : allPerms7 (checkCanon .Z8) [1] [7] [1,2,3,4,5,6,7] = true := match chk_z8_16 with | _ => (by decide +kernel)
private theorem chk_z8_2a : allPerms7 (checkCanon .Z8) [2] [1,3,4] [1,2,3,4,5,6,7] = true := match chk_z8_17 with | _ => (by decide +kernel)
private theorem chk_z8_2b : allPerms7 (checkCanon .Z8) [2] [5,6,7] [1,2,3,4,5,6,7] = true := match chk_z8_2a with | _ => (by decide +kernel)
private theorem chk_z8_3 : allPerms7 (checkCanon .Z8) [3,4,5,6,7] [1,2,3,4,5,6,7] [1,2,3,4,5,6,7] = true := match chk_z8_2b with | _ => (by decide +kernel)

private lemma checkCanon_all (g : Group5) (e : Equiv.Perm (Fin 8)) (h0 : e 0 = 0)
    (hc : isCanon g (toR8 e) = true) : checkPerm g (toR8 e) = true := by
  have hmem7 : ∀ i : Fin 8, i ≠ 0 → (e i).val ∈ ([1,2,3,4,5,6,7] : List ℕ) := fun i hi => by
    have hne : (e i).val ≠ 0 := fun h => hi (e.injective ((Fin.ext h).trans h0.symm))
    have hlt := (e i).isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hm1 := hmem7 1 (by decide)
  have hm2 := hmem7 2 (by decide)
  have hm3 := hmem7 3 (by decide)
  have hne12 : (e 1).val ≠ (e 2).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have hne13 : (e 1).val ≠ (e 3).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have hne23 : (e 2).val ≠ (e 3).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have hcheck : checkCanon g (toR8 e) = true := by
    cases g with
    | Z23 =>
      simp only [isCanon, isAutCanon, toR8, Bool.and_eq_true, Nat.beq_eq] at hc
      exact allPerms7_sound _ _ _ _ chk_z23 e h0 (by simp [hc.1.1]) (by simp [hc.1.2])
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
    | Q8 =>
      by_cases h1 : (e 1).val ≤ 2
      · exact allPerms7_sound _ _ _ _ chk_q8_1 e h0 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 ⊢; omega) hm2 hm3
      · exact allPerms7_sound _ _ _ _ chk_q8_2 e h0 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 ⊢; omega) hm2 hm3
    | D4 =>
      by_cases h1 : (e 1).val = 1
      · by_cases h2a : (e 2).val ≤ 3
        · exact allPerms7_sound _ _ _ _ chk_d4_1a e h0 (by simp [h1]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢; omega) hm3
        · by_cases h2b : (e 2).val ≤ 5
          · exact allPerms7_sound _ _ _ _ chk_d4_1b e h0 (by simp [h1]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢; omega) hm3
          · exact allPerms7_sound _ _ _ _ chk_d4_1c e h0 (by simp [h1]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢; omega) hm3
      · by_cases h1b : (e 1).val = 2
        · by_cases h2a : (e 2).val ≤ 4
          · exact allPerms7_sound _ _ _ _ chk_d4_2a e h0 (by simp [h1b]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢; omega) hm3
          · exact allPerms7_sound _ _ _ _ chk_d4_2b e h0 (by simp [h1b]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢; omega) hm3
        · by_cases h1c : (e 1).val = 3
          · exact allPerms7_sound _ _ _ _ chk_d4_3 e h0 (by simp [h1c]) hm2 hm3
          · exact allPerms7_sound _ _ _ _ chk_d4_4 e h0 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 ⊢; omega) hm2 hm3
    | Z42 =>
      by_cases h1 : (e 1).val = 1
      · have h2cases : (e 2).val = 2 ∨ (e 2).val = 3 ∨ (e 2).val = 4 ∨ (e 2).val = 5 ∨ (e 2).val = 6 ∨ (e 2).val = 7 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2; omega
        rcases h2cases with h2 | h2 | h2 | h2 | h2 | h2
        · exact allPerms7_sound _ _ _ _ chk_z42_12 e h0 (by simp [h1]) (by simp [h2]) hm3
        · exact allPerms7_sound _ _ _ _ chk_z42_13 e h0 (by simp [h1]) (by simp [h2]) hm3
        · exact allPerms7_sound _ _ _ _ chk_z42_14 e h0 (by simp [h1]) (by simp [h2]) hm3
        · exact allPerms7_sound _ _ _ _ chk_z42_15 e h0 (by simp [h1]) (by simp [h2]) hm3
        · exact allPerms7_sound _ _ _ _ chk_z42_16 e h0 (by simp [h1]) (by simp [h2]) hm3
        · exact allPerms7_sound _ _ _ _ chk_z42_17 e h0 (by simp [h1]) (by simp [h2]) hm3
      · by_cases h1b : (e 1).val = 2
        · exact allPerms7_sound _ _ _ _ chk_z42_2 e h0 (by simp [h1b]) hm2 hm3
        · exact allPerms7_sound _ _ _ _ chk_z42_3 e h0 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 ⊢; omega) hm2 hm3
    | Z8 =>
      by_cases h1 : (e 1).val = 1
      · have h2cases : (e 2).val = 2 ∨ (e 2).val = 3 ∨ (e 2).val = 4 ∨ (e 2).val = 5 ∨ (e 2).val = 6 ∨ (e 2).val = 7 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2; omega
        rcases h2cases with h2 | h2 | h2 | h2 | h2 | h2
        · by_cases h3a : (e 3).val ≤ 5
          · exact allPerms7_sound _ _ _ _ chk_z8_12a e h0 (by simp [h1]) (by simp [h2]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
          · exact allPerms7_sound _ _ _ _ chk_z8_12b e h0 (by simp [h1]) (by simp [h2]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
        · by_cases h3a : (e 3).val ≤ 5
          · exact allPerms7_sound _ _ _ _ chk_z8_13a e h0 (by simp [h1]) (by simp [h2]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
          · exact allPerms7_sound _ _ _ _ chk_z8_13b e h0 (by simp [h1]) (by simp [h2]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
        · by_cases h3a : (e 3).val ≤ 5
          · exact allPerms7_sound _ _ _ _ chk_z8_14a e h0 (by simp [h1]) (by simp [h2]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
          · exact allPerms7_sound _ _ _ _ chk_z8_14b e h0 (by simp [h1]) (by simp [h2]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
        · by_cases h3a : (e 3).val ≤ 4
          · exact allPerms7_sound _ _ _ _ chk_z8_15a e h0 (by simp [h1]) (by simp [h2]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
          · exact allPerms7_sound _ _ _ _ chk_z8_15b e h0 (by simp [h1]) (by simp [h2]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3 ⊢; omega)
        · exact allPerms7_sound _ _ _ _ chk_z8_16 e h0 (by simp [h1]) (by simp [h2]) hm3
        · exact allPerms7_sound _ _ _ _ chk_z8_17 e h0 (by simp [h1]) (by simp [h2]) hm3
      · by_cases h1b : (e 1).val = 2
        · by_cases h2a : (e 2).val ≤ 4
          · exact allPerms7_sound _ _ _ _ chk_z8_2a e h0 (by simp [h1b]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢; omega) hm3
          · exact allPerms7_sound _ _ _ _ chk_z8_2b e h0 (by simp [h1b]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2 ⊢; omega) hm3
        · exact allPerms7_sound _ _ _ _ chk_z8_3 e h0 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 ⊢; omega) hm2 hm3
  simpa [checkCanon, hc] using hcheck

private theorem bound_group5 (g : Group5) (e : Equiv.Perm (Fin 8)) :
    crossCount (fun i j => e (g.mul i j)) ≤ 268 := by
  obtain ⟨e', h0, hc, hcc⟩ := exists_canon g e
  rw [hcc]
  exact checkPerm_sound g e' (checkCanon_all g e' h0 hc)

end OMA.P_oeis_a351413_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a351413_R1_H2_R1.H1 := by
  intro T _ hCol h0l h0r hAssoc
  obtain ⟨g, e, he⟩ := OMA.P_oeis_a351413_R1_H2_R1_H1.classify_group8 T hCol h0l h0r hAssoc
  change OMA.P_oeis_a351413_R1_H2_R1_H1.crossCount T ≤ 268
  rw [← OMA.P_oeis_a351413_R1_H2_R1_H1.crossCount_relabel T e e]
  have hfun : (fun i j => T (e i) (e j)) = (fun i j => e (g.mul i j)) := by
    funext i j; exact he i j
  rw [hfun]
  exact OMA.P_oeis_a351413_R1_H2_R1_H1.bound_group5 g e
