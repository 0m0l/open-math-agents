import OMAStatements.S_mo_360194

-- Credit: @mjkang-estrella

open OMA.S_mo_360194 in
/-- A ring hom transports Pfister-form values. -/
theorem OMA.S_mo_360194.pfisterForm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (a : Fin n → R) (x : Finset (Fin n) → R) :
    φ (pfisterForm a x) = pfisterForm (fun k => φ (a k)) (fun T => φ (x T)) := by
  simp only [pfisterForm, map_sum, map_mul, map_prod, map_neg, map_pow]

theorem OMA.solution : type_of% @OMA.S_mo_360194.main := by
  intro n G _ f _ hstep a ha
  choose j b hb using fun k => Ring.DirectLimit.exists_of (G := G) (f := fun i j h => f i j h) (a k)
  set m := Finset.univ.sup j with hm
  have hjm : ∀ k, j k ≤ m := fun k => Finset.le_sup (Finset.mem_univ k)
  set c : Fin n → G m := fun k => f (j k) m (hjm k) (b k) with hcdef
  have hc : ∀ k, Ring.DirectLimit.of G (fun i j h => f i j h) m (c k) = a k := by
    intro k
    rw [hcdef]
    simp only
    rw [Ring.DirectLimit.of_f (G := G) (f := fun i j h => f i j h), hb]
  have hc0 : ∀ k, c k ≠ 0 := fun k h => ha k (by rw [← hc k, h, map_zero])
  obtain ⟨x, hx0, hx⟩ := hstep m c hc0
  set φ := Ring.DirectLimit.of G (fun i j h => f i j h) (m + 1) with hφ
  have hinj : Function.Injective φ :=
    Ring.DirectLimit.of_injective (G := G) (f' := fun i j h => f i j h) (fun i j h => (f i j h).injective) _
  refine ⟨fun S => φ (x S), ?_, ?_⟩
  · intro h
    apply hx0
    funext S
    apply hinj
    simpa using congrFun h S
  · have key := OMA.S_mo_360194.pfisterForm_map φ (fun k => f m (m + 1) (Nat.le_succ m) (c k)) x
    have hφc : (fun k => φ (f m (m + 1) (Nat.le_succ m) (c k))) = a := by
      funext k
      rw [hφ, Ring.DirectLimit.of_f (G := G) (f := fun i j h => f i j h), hc]
    rw [hφc, hx, map_zero] at key
    exact key.symm
