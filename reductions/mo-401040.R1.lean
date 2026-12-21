import OMAStatements.S_mo_401040

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_401040_R1

open OMA.S_mo_401040 (semiPoly Polybounded Topologizable)

/-- The abelian case: a finite polynomial cover forces a uniform positive exponent. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G], Polybounded G →
    ∃ N : ℕ, 0 < N ∧ ∀ x : G, x ^ N = 1

/-- The remaining construction: a nonabelian witness with an element of infinite order. -/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G), Countable G ∧ Polybounded G ∧ ¬ Topologizable G ∧
    (∃ a b : G, a * b ≠ b * a) ∧ ∃ x : G, ¬ IsOfFinOrder x

lemma prod_insert_const {G : Type} [CommGroup G] (x : G) (l : List G) :
    (l.map fun a => x * a).prod = l.prod * x ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
    ac_rfl

private lemma semiPoly_normal {G : Type} [CommGroup G] (l : List G) (x : G) :
    semiPoly l x = l.prod * x ^ (l.length - 1) := by
  cases l with
  | nil => simp [semiPoly]
  | cons a l => simp [semiPoly, prod_insert_const, mul_assoc]

/-- Among the first `L.length + 1` powers of `x`, two use the same polynomial.
Their exponent difference times that polynomial's degree divides a fixed factorial. -/
theorem abelian_case : H1 := by
  intro G _ hG
  classical
  obtain ⟨L, hlen, hcover⟩ := hG
  let B := L.length * (L.map List.length).sum
  refine ⟨B.factorial, Nat.factorial_pos _, ?_⟩
  intro x
  have hchoose (i : Fin (L.length + 1)) :
      ∃ j : Fin L.length, semiPoly (L.get j) (x ^ i.val) = 1 :=
    List.exists_mem_iff_get.mp (hcover (x ^ i.val))
  choose f hf using hchoose
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hord : ∃ p q : Fin (L.length + 1), p.val < q.val ∧ f p = f q := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨p, q, hpq, hpq'⟩ := hord
  let l := L.get (f q)
  have hl : l ∈ L := List.get_mem _ _
  let d := l.length - 1
  have hd : 0 < d := by
    have := hlen l hl
    dsimp [d]
    omega
  have hp := hf p
  rw [hpq'] at hp
  have hq := hf q
  change semiPoly l (x ^ p.val) = 1 at hp
  change semiPoly l (x ^ q.val) = 1 at hq
  rw [semiPoly_normal, ← pow_mul] at hp hq
  have he : x ^ (q.val * d) = x ^ (p.val * d) :=
    mul_left_cancel (hq.trans hp.symm)
  have hlt : p.val * d < q.val * d := Nat.mul_lt_mul_of_pos_right hpq hd
  have hdvd : q.val * d - p.val * d ∣ B.factorial := by
    apply Nat.dvd_factorial (by omega)
    have hqL : q.val ≤ L.length := Nat.le_of_lt_succ q.isLt
    have hdL : d ≤ (L.map List.length).sum :=
      (Nat.sub_le _ _).trans (List.le_sum_of_mem (List.mem_map_of_mem hl))
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hqL hdL)
  have hkill : x ^ (q.val * d - p.val * d) = 1 := by
    rw [pow_sub x hlt.le, he, mul_inv_cancel]
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, pow_mul, hkill, one_pow]

private lemma infinite_order_iff_embedding (G : Type) [Group G] :
    (∃ x : G, ¬ IsOfFinOrder x) ↔
      ∃ f : Multiplicative ℤ →* G, Function.Injective f := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨zpowersHom G x, ?_⟩
    intro a b hab
    apply Multiplicative.toAdd.injective
    apply (injective_zpow_iff_not_isOfFinOrder.mpr hx)
    simpa only [zpowersHom_apply] using hab
  · rintro ⟨f, hf⟩
    let x := (zpowersHom G).symm f
    have hx : zpowersHom G x = f := (zpowersHom G).apply_symm_apply f
    refine ⟨x, injective_zpow_iff_not_isOfFinOrder.mp ?_⟩
    intro a b hab
    apply Multiplicative.ofAdd.injective
    apply hf
    rw [← hx, zpowersHom_apply, zpowersHom_apply]
    exact hab

/-- The abelian result is used in the reverse direction: any witness to the question
must have a noncommuting pair, because a positive exponent precludes infinite order. -/
private lemma remaining_case_iff (h₁ : H1) : H2 ↔
    ∃ (G : Type) (_ : Group G), Countable G ∧ Polybounded G ∧ ¬ Topologizable G ∧
      ∃ f : Multiplicative ℤ →* G, Function.Injective f := by
  constructor
  · rintro ⟨G, g, hc, hp, ht, _, hx⟩
    exact ⟨G, g, hc, hp, ht, (infinite_order_iff_embedding G).mp hx⟩
  · rintro ⟨G, g, hc, hp, ht, hf⟩
    have hx := (infinite_order_iff_embedding G).mpr hf
    refine ⟨G, g, hc, hp, ht, ?_, hx⟩
    by_contra! hcomm
    let cg : CommGroup G := { g with mul_comm := hcomm }
    obtain ⟨N, hN, hpow⟩ := @h₁ G cg hp
    obtain ⟨x, hx⟩ := hx
    exact hx (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hpow x⟩)

theorem main : H1 → H2 → type_of% @OMA.S_mo_401040.main := by
  intro h₁ h₂
  exact (remaining_case_iff h₁).mp h₂

end OMA.R_mo_401040_R1
