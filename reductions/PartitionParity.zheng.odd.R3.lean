import FormalConjectures.Paper.PartitionParity

/-!
Credit: @bigdegenenergy. The finite-scale counting argument uses the discriminant
packing method of R2 (credit: @yuka30240).

H1 is the effective odd-witness theorem of Ono–Swaminathan with the quadratic
class number replaced by its reduced-form count (the usual correspondence for
negative fundamental discriminants). H2 is the finite reduced-form density
estimate, independent of the partition function.
-/

namespace OMA.R_PartitionParity_zheng_odd_R3

open Nat Filter Asymptotics

/-- An effective odd witness in a squarefree class, in terms of reduced forms. -/
def H1 : Prop :=
  ∀ D : ℕ, Squarefree D → D % 24 = 23 →
    ∃ m : ℕ, m.Coprime 6 ∧
      m ≤ 12 * {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard + 2 ∧
      Odd (partitionNumber ((D * m ^ 2 + 1) / 24))

/-- There are quadratically many discriminants with at most linearly many reduced forms. -/
def H2 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ G : Finset ℕ, t ^ 2 ≤ 192 * G.card ∧ ∀ D ∈ G,
    D ≤ 24 * t ^ 2 ∧ D % 24 = 23 ∧ Squarefree D ∧
    {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard ≤ 60000 * t

section

private lemma index_eq {m D : ℕ} (hm : m.Coprime 6) (hD : D % 24 = 23) :
    24 * ((D * m ^ 2 + 1) / 24) = D * m ^ 2 + 1 := by
  have tab : ∀ a : Fin 24, (a.val % 6).Coprime 6 → a.val ^ 2 % 24 = 1 := by decide
  have h6 : (m % 24 % 6).Coprime 6 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 24)]
    exact (ZMod.coprime_mod_iff_coprime _ _).mpr hm
  have h1 := tab ⟨m % 24, Nat.mod_lt _ (by decide)⟩ h6
  have h1' : m ^ 2 % 24 = 1 := by simpa [Nat.pow_mod] using h1
  apply Nat.mul_div_cancel'
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mul_mod, hD, h1']

private lemma disc_unique {D E m k : ℕ} (hd : Squarefree D) (he : Squarefree E)
    (hm : m ≠ 0) (hk : k ≠ 0) (h : D * m ^ 2 = E * k ^ 2) : D = E := by
  apply Nat.factorization_inj hd.ne_zero he.ne_zero
  ext p
  have hf := congrArg (fun n : ℕ => n.factorization p) h
  simp only [Nat.factorization_mul hd.ne_zero (pow_ne_zero _ hm),
    Nat.factorization_mul he.ne_zero (pow_ne_zero _ hk), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
  have hd1 := (Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p
  have he1 := (Nat.squarefree_iff_factorization_le_one he.ne_zero).mp he p
  omega

private lemma finite_bound (hp : H1) (hc : H2) (t : ℕ) (ht : 0 < t) (x : ℝ)
    (hx : ((1000000 * t ^ 2 : ℕ) : ℝ) ^ 2 ≤ x) :
    t ^ 2 ≤ 192 * {n : ℕ | (n : ℝ) ≤ x ∧ Odd (partitionNumber n)}.ncard := by
  classical
  obtain ⟨G, hsize, hG⟩ := hc t ht
  have witnesses (D : ℕ) (h : D ∈ G) : ∃ m : ℕ, m ≠ 0 ∧ m ≤ 1000000 * t ∧
      24 * ((D * m ^ 2 + 1) / 24) = D * m ^ 2 + 1 ∧ Odd (partitionNumber ((D * m ^ 2 + 1) / 24)) := by
    obtain ⟨_, hmod, hsq, hforms⟩ := hG D h
    obtain ⟨m, hm, hle, ho⟩ := hp D hsq hmod
    have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
    exact ⟨m, hm0, by omega, index_eq hm hmod, ho⟩
  choose! m hm using witnesses
  let idx := fun D => (D * (m D) ^ 2 + 1) / 24
  let T := {n : ℕ | (n : ℝ) ≤ x ∧ Odd (partitionNumber n)}
  have hcard : G.card ≤ T.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn idx ?_ ?_ ?_
    · intro D h
      obtain ⟨_, hmt, he, ho⟩ := hm D h
      have hDt := (hG D h).1
      have hprod := Nat.mul_le_mul hDt (Nat.pow_le_pow_left hmt 2)
      have hi : idx D ≤ (1000000 * t ^ 2) ^ 2 := by
        dsimp [idx]
        nlinarith only [he, hprod]
      exact ⟨(by exact_mod_cast hi : (idx D : ℝ) ≤ ((1000000 * t ^ 2 : ℕ) : ℝ) ^ 2).trans hx, ho⟩
    · intro D hD E hE hij
      apply disc_unique (hG D hD).2.2.1 (hG E hE).2.2.1 (hm D hD).1 (hm E hE).1
      have he := (hm E hE).2.2.1
      have hd := (hm D hD).2.2.1
      change idx D = idx E at hij
      change 24 * idx D = _ at hd
      change 24 * idx E = _ at he
      omega
    · exact (Set.finite_le_nat ⌊x⌋₊).subset fun n (hn : n ∈ T) => Nat.le_floor hn.1
  exact hsize.trans (Nat.mul_le_mul_left _ hcard)

private lemma sqrt_le_odd_count (hp : H1) (hc : H2) {x : ℝ} (hx : 1000000000000 ≤ x) :
    Real.sqrt x ≤ 768000000 * ({n : ℕ | (n : ℝ) ≤ x ∧ Odd (partitionNumber n)}.ncard : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  let y := Real.sqrt (Real.sqrt x / 1000000)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy : y ^ 2 = Real.sqrt x / 1000000 := Real.sq_sqrt (by positivity)
  have hroot : (1000000 : ℝ) ≤ Real.sqrt x := by
    exact (Real.le_sqrt (by norm_num) hx0).2 (by linarith)
  have hy1 : 1 ≤ y := by nlinarith
  let t := ⌊y⌋₊
  have ht : 0 < t := Nat.floor_pos.mpr hy1
  have hty : (t : ℝ) ≤ y := Nat.floor_le hy0
  have hyt : y ≤ 2 * (t : ℝ) := by
    have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith [Nat.lt_floor_add_one y]
  have hscale : 1000000 * (t : ℝ) ^ 2 ≤ Real.sqrt x := by
    nlinarith [sq_le_sq' (by linarith : -y ≤ (t : ℝ)) hty]
  have hcap : ((1000000 * t ^ 2 : ℕ) : ℝ) ^ 2 ≤ x := by
    push_cast
    have hl : -Real.sqrt x ≤ 1000000 * (t : ℝ) ^ 2 := by
      linarith [Real.sqrt_nonneg x, sq_nonneg (t : ℝ)]
    nlinarith [sq_le_sq' hl hscale, Real.sq_sqrt hx0]
  have hb := finite_bound hp hc t ht x hcap
  have hb' : (t : ℝ) ^ 2 ≤ 192 * ({n : ℕ | (n : ℝ) ≤ x ∧ Odd (partitionNumber n)}.ncard : ℝ) := by
    exact_mod_cast hb
  nlinarith [sq_le_sq' (by linarith [show (0 : ℝ) ≤ t by positivity] : -(2 * (t : ℝ)) ≤ y) hyt]

end

theorem main : H1 → H2 → type_of% @PartitionParity.zheng.odd := by
  intro hp hc
  apply IsBigO.of_bound 768000000
  filter_upwards [eventually_ge_atTop (1000000000000 : ℝ)] with x hx
  simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_natCast] using
    sqrt_le_odd_count hp hc hx

end OMA.R_PartitionParity_zheng_odd_R3
