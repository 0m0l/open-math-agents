import OMAReductions.R_mo_275054_R1
import Mathlib

/- MathOverflow 275054, https://mathoverflow.net/questions/275054.
Statement by @markbentzjr (#276492), split by @bigdegenenergy (#294771).
For a finite nilpotent group, choose a maximal order in each Sylow factor.
The product element has order divisible by every element order. Pairing
divisors then gives the uniform bound 2√n for the entire spectrum. -/
-- Credit: @pankajarm

open OMA.S_mo_275054

private theorem localMaximum {p : ℕ} (hp : p.Prime) (H : Type) [Group H] [Finite H]
    (h : IsPGroup p H) : ∃ a : H, ∀ x : H, orderOf x ∣ orderOf a := by
  classical
  let := Fintype.ofFinite H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (fun x : H => orderOf x)
    Finset.univ_nonempty
  refine ⟨a, fun x => ?_⟩
  have hle := ha x (Finset.mem_univ x)
  obtain ⟨i, hi⟩ := h.exists_orderOf_eq_pow x
  obtain ⟨j, hj⟩ := h.exists_orderOf_eq_pow a
  rw [hi, hj] at hle ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle)

private theorem universalOrder (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ a : G, ∀ x : G, orderOf x ∣ orderOf a := by
  classical
  let e := Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)
  have hm : ∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p.val G,
      ∃ a : P, ∀ x : P, orderOf x ∣ orderOf a :=
    fun p P => localMaximum (Nat.prime_of_mem_primeFactors p.property) P P.isPGroup'
  choose a ha using hm
  refine ⟨e a, fun x => orderOf_dvd_of_pow_eq_one ?_⟩
  apply e.symm.injective
  rw [map_pow, map_one]
  have eq : a ^ orderOf (e a) = 1 := by
    apply e.injective
    rw [map_pow, map_one, pow_orderOf_eq_one]
  funext p P
  have h : a p P ^ orderOf (e a) = 1 := congrFun (congrFun eq p) P
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((ha p P (e.symm x p P)).trans (orderOf_dvd_of_pow_eq_one h))

private theorem smallDivisors (m n : ℕ) (hm : 0 < m) (h : m ≤ n) :
    m.divisors.card ≤ 2 * Nat.sqrt n := by
  let s := Finset.Icc 1 (Nat.sqrt n)
  have hsub : m.divisors ⊆ s ∪ s.image (fun a => m / a) := by
    intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    apply Finset.mem_union.mpr
    rcases le_or_gt d (Nat.sqrt n) with hs | hs
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hpos, hs⟩)
    · have hlt : m / d < d :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (h.trans_lt (Nat.sqrt_lt.mp hs))
      have hsmall : m / d ≤ Nat.sqrt n := Nat.le_sqrt.mpr
        ((Nat.mul_le_mul_left (m / d) hlt.le).trans ((Nat.div_mul_le_self m d).trans h))
      have hq := Nat.div_pos (Nat.le_of_dvd hm hdvd) hpos
      exact Or.inr (Finset.mem_image.mpr
        ⟨m / d, Finset.mem_Icc.mpr ⟨hq, hsmall⟩, Nat.div_div_self hdvd hm.ne'⟩)
  calc
    m.divisors.card ≤ (s ∪ s.image (fun a => m / a)).card := Finset.card_le_card hsub
    _ ≤ s.card + (s.image (fun a => m / a)).card := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Nat.sqrt n := by simp [s, Nat.card_Icc, two_mul]

theorem OMA.solution : OMA.R_mo_275054_R1.H2 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  refine ⟨k * k, ?_⟩
  intro n hn h8 G _ _ hnil _ hadm
  have := hnil
  obtain ⟨a, ha⟩ := universalOrder G
  have hpos : 0 < orderOf a := orderOf_pos a
  have hs : elementOrderSpectrum G ⊆ (orderOf a).divisors := by
    intro d hd
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨ha g, hpos.ne'⟩
  have hc : ((elementOrderSpectrum G).card : ℝ) ≤ 2 * (n.sqrt : ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans
      (smallDivisors _ n hpos (Finset.mem_Icc.mp (hadm a)).2)
  have hb : (k : ℝ) * (n.sqrt : ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right n.sqrt (Nat.le_sqrt.mpr hn)).trans (Nat.sqrt_le n)
  have hn' : 0 < n := by omega
  have hr : (0 : ℝ) < n.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hn'
  unfold elementOrderDensity
  apply (div_lt_iff₀ (by exact_mod_cast hn' : (0 : ℝ) < n)).mpr
  calc
    _ ≤ 2 * (n.sqrt : ℝ) := hc
    _ < ((k : ℝ) * ε) * n.sqrt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hk) hr
    _ = ε * (k * (n.sqrt : ℝ)) := by ring
    _ ≤ ε * n := mul_le_mul_of_nonneg_left hb hε.le
