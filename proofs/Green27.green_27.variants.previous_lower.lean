import FormalConjectures.GreensOpenProblems.«27»

/-! A collision in the four-bin coloring lifts a dilate of the finite set
to an integer interval short enough for its maximum to have a unique double. -/

open Filter Finset Real Green27

private lemma sf {p u v : ℕ} (hp : 0 < p) (h : 4 * u / p = 4 * v / p) :
    -(p:ℤ) < 4 * ((u:ℤ) - v) ∧ 4 * ((u:ℤ) - v) < p := by
  have h1 := Nat.mod_add_div (4 * u) p
  have := Nat.mod_add_div (4 * v) p
  have := Nat.mod_lt (4 * u) hp
  have := Nat.mod_lt (4 * v) hp
  rw [h] at h1
  omega

private lemma key {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)} (hA : A.Nonempty)
    (hu : HasNoUniqueRepresentation A) : p ≤ 4 ^ A.card := by
  by_contra! hlt
  obtain ⟨l1, l2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (l : ZMod p) (a : A) =>
    (⟨4 * (l * a).val / p, Nat.div_lt_of_lt_mul (by have := (l * a).val_lt; omega)⟩ : Fin 4))
    (by simpa [ZMod.card])
  let g a : ℤ := ((l2 * a).val : ℤ) - (l1 * a).val
  have hg_cast : ∀ a, (g a : ZMod p) = (l2 - l1) * a := fun a => by simp [g, sub_mul]
  have hg_bound (a) (ha : a ∈ A) : -(p : ℤ) < 4 * g a ∧ 4 * g a < p :=
    sf hp.out.pos (Fin.mk.inj (congrFun heq ⟨a, ha⟩)).symm
  have hg_inj : Function.Injective g := fun a b hab =>
    mul_left_cancel₀ (sub_ne_zero.2 hne.symm) (by rw [← hg_cast, ← hg_cast, hab])
  obtain ⟨a0, ha0, hmax⟩ := A.exists_max_image g hA
  exact Set.eq_empty_iff_forall_notMem.1 hu _ ⟨(a0, a0), ha0, ha0, rfl, fun a1 h1 a2 h2 hs => Or.inl <| by
    have := hg_bound a1 h1
    have := hg_bound a2 h2
    have := hg_bound a0 ha0
    have := Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (g a1 + g a2 - 2 * g a0) p).1
        (by push_cast; linear_combination hg_cast a1 + hg_cast a2 - 2 * hg_cast a0 + (l2 - l1) * hs))
      (abs_lt.2 (by omega))
    have := hmax a1 h1
    have := hmax a2 h2
    dsimp
    exact ⟨hg_inj (by omega), hg_inj (by omega)⟩⟩

private lemma univ_nur {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    HasNoUniqueRepresentation (univ : Finset (ZMod p)) := by
  rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
  rintro n ⟨q, -, -, -, huniq⟩
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({q.1, q.2} : Finset (ZMod p))) (t := univ)
    (by simpa [ZMod.card] using card_le_two.trans_lt (by omega : 2 < p))
  rcases huniq a (by simp) (n - a) (by simp) (by ring) with h | h <;> exact ha (by simp [h.1])

theorem OMA.solution : type_of% @Green27.green_27.variants.previous_lower := by
  refine .of_bound (log 4) ?_
  filter_upwards [inter_mem_inf (mem_atTop 3) (mem_principal_self _)] with p ⟨hp3, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  have hlog : 0 < log 4 := by positivity
  have : log p ≤ m p * log 4 := by
    refine (div_le_iff₀ hlog).1 (le_csInf ⟨_, .univ, by simpa using hp.two_le, univ_nur hp3, rfl⟩ ?_)
    rintro _ ⟨A, h2, hA, rfl⟩
    rw [div_le_iff₀ hlog, ← log_pow]
    exact log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast key (card_pos.1 (by omega)) hA)
  rw [norm_of_nonneg (log_natCast_nonneg p)]
  nlinarith [le_norm_self (m p)]
