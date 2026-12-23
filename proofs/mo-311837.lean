import OMAStatements.S_mo_311837

-- Problem: Pairing the Arf invariant with the Stiefel-Whitney class
-- Upstream: statements/mo-311837.lean (declaration OMA.S_mo_311837.main)
-- Credit: @TeranUpchurch

theorem OMA.solution : type_of% @OMA.S_mo_311837.main := by
  intro V _ _ _ _ q hnd
  have key1 : ∀ a b : ZMod 2, (if a = 0 then (1 : ℤ) else -1) *
      (if b = 0 then (1 : ℤ) else -1) =
      (if a + b = 0 then (1 : ℤ) else -1) := by decide +kernel
  have key2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide +kernel
  have key3 : ∀ a : ZMod 2, (if a + 1 = 0 then (1 : ℤ) else -1) =
      - (if a = 0 then (1 : ℤ) else -1) := by decide +kernel
  have key4 : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
  set ε : V → ℤ := fun x => if q x = 0 then (1 : ℤ) else -1 with hεdef
  have hε : ∀ x y : V, ε x * ε y = (if q x + q y = 0 then (1 : ℤ) else -1) := by
    intro x y
    exact key1 (q x) (q y)
  have hquad : ∀ x z : V, q x + q (x + z) = q z + QuadraticMap.polar q x z := by
    intro x z
    have hpol : q (x + z) = q x + q z + QuadraticMap.polar q x z := by
      show q (x + z) = q x + q z + (q (x + z) - q x - q z)
      abel
    rw [hpol]
    have hxx : q x + q x = 0 := key4 (q x)
    calc q x + (q x + q z + QuadraticMap.polar q x z)
        = (q x + q x) + (q z + QuadraticMap.polar q x z) := by abel
      _ = q z + QuadraticMap.polar q x z := by rw [hxx, zero_add]
  have hvanish : ∀ z : V, z ≠ 0 →
      (∑ x : V, (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1)) = 0 := by
    intro z hz
    obtain ⟨y0, hy0⟩ := hnd z hz
    have hy0' : QuadraticMap.polar q y0 z ≠ 0 := by
      have hc : QuadraticMap.polar q y0 z = QuadraticMap.polar q z y0 :=
        QuadraticMap.polar_comm (⇑q) y0 z
      rw [hc]
      exact hy0
    have h1 : QuadraticMap.polar q y0 z = 1 := key2 _ hy0'
    have hflip : ∀ x : V, (if QuadraticMap.polar q (x + y0) z = 0 then (1 : ℤ) else -1) =
        - (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1) := by
      intro x
      rw [QuadraticMap.polar_add_left, h1]
      exact key3 _
    have hsum2 : (∑ x : V, (if QuadraticMap.polar q (x + y0) z = 0 then (1 : ℤ) else -1)) =
        ∑ x : V, (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1) := by
      have h := Equiv.sum_comp (Equiv.addLeft y0)
        (fun x : V => (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1))
      rw [← h]
      apply Finset.sum_congr rfl
      intro x _
      change (if QuadraticMap.polar q (x + y0) z = 0 then (1 : ℤ) else -1) =
        (if QuadraticMap.polar q (y0 + x) z = 0 then (1 : ℤ) else -1)
      rw [add_comm x y0]
    have heq : (∑ x : V, (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1)) =
        -∑ x : V, (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1) := by
      calc (∑ x : V, (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1))
          = ∑ x : V, (if QuadraticMap.polar q (x + y0) z = 0 then (1 : ℤ) else -1) :=
            hsum2.symm
        _ = ∑ x : V, - (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1) :=
            Finset.sum_congr rfl fun x _ => hflip x
        _ = -∑ x : V, (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1) :=
            Finset.sum_neg_distrib (s := Finset.univ)
              (f := fun x : V => if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1)
    linarith
  have hmain : (∑ x : V, ε x) ^ 2 =
      ∑ z : V, ε z * (∑ x : V, (if QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1)) := by
    rw [sq, Finset.sum_mul_sum]
    have step1 : ∀ x : V, (∑ y : V, ε x * ε y) =
        ∑ z : V, (if q z + QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1) := by
      intro x
      rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y : V => ε x * ε y)]
      apply Finset.sum_congr rfl
      intro z _
      show ε x * ε (x + z) = (if q z + QuadraticMap.polar q x z = 0 then (1 : ℤ) else -1)
      rw [hε x (x + z), hquad x z]
    rw [Finset.sum_congr rfl (fun x _ => step1 x), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact (key1 (q z) (QuadraticMap.polar q x z)).symm
  rw [hmain]
  rw [Finset.sum_eq_single (0 : V)]
  · have hε0 : ε 0 = 1 := by simp [hεdef]
    have hpol0 : ∀ x : V, QuadraticMap.polar q x (0 : V) = 0 :=
      fun x => QuadraticMap.polar_zero_right q x
    simp [hε0, hpol0]
  · intro z _ hz
    rw [hvanish z hz, mul_zero]
  · simp
