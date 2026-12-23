import OMAStatements.S_mo_250801

-- Credit: @RGerhardt-Pressmind. Norm identities and the primitive-triple setup
-- are adapted from @KoaOkano's mo-250801.R1, pull request #115088.
-- The shared-prime transfer was also proved by @Jerry1-cell in Desk note #1118209.
/-! The new descent transfers a common prime from two coefficients to the third.
This divides their product by that prime. It forces all three pairs to be
coprime in a minimal obstruction, even when one coefficient equals one.
The new ternary lattice criterion removes all triples passing the cyclic
quadratic-residue tests, independently of k. The open remainder retains the
norm exclusions from the first reduction. -/
namespace OMA.R_mo_250801_R2

private def binaryNorm (k x y : ℤ) : ℤ := x ^ 2 + k * y ^ 2

private def IsNorm (k : ℤ) (a : ℕ) : Prop :=
  ∃ x y : ℤ, binaryNorm k x y = (a : ℤ)

private def Solves (k : ℤ) (a b c : ℕ) : Prop :=
  ∃ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
    (a : ℤ) * binaryNorm k x₁ y₁ + (b : ℤ) * binaryNorm k x₂ y₂ +
      (c : ℤ) * binaryNorm k x₃ y₃ = (a : ℤ) * b * c

private def NormPrimitive (k : ℤ) (a : ℕ) : Prop :=
  ∀ d : ℕ, 1 < d → d ∣ a → ¬ IsNorm k d

private def NoNormPair (k : ℤ) (a b c : ℕ) : Prop :=
  ¬ IsNorm k (a * b) ∧ ¬ IsNorm k (b * c) ∧ ¬ IsNorm k (c * a)

private theorem norm_mul (k x y u v : ℤ) :
    binaryNorm k (x * u - k * y * v) (x * v + y * u) =
      binaryNorm k x y * binaryNorm k u v := by
  unfold binaryNorm
  ring

private theorem norm_square (k : ℤ) (d : ℕ) : IsNorm k (d * d) := by
  refine ⟨d, 0, ?_⟩
  simp [binaryNorm, pow_two]

private theorem first_of_product {k : ℤ} {a b c : ℕ} (h : IsNorm k (b * c)) :
    Solves k a b c := by
  obtain ⟨x, y, hx⟩ := h
  refine ⟨x, y, 0, 0, 0, 0, ?_⟩
  rw [hx, Nat.cast_mul]
  simp [binaryNorm, mul_assoc]

private theorem third_of_product {k : ℤ} {a b c : ℕ} (h : IsNorm k (a * b)) :
    Solves k a b c := by
  obtain ⟨x, y, hx⟩ := h
  refine ⟨0, 0, 0, 0, x, y, ?_⟩
  rw [hx, Nat.cast_mul]
  simp [binaryNorm]
  ring

private theorem rotate {k : ℤ} {a b c : ℕ} (h : Solves k a b c) : Solves k b c a := by
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx⟩ := h
  refine ⟨x₂, y₂, x₃, y₃, x₁, y₁, ?_⟩
  linear_combination hx

private theorem restore_norm_factor {k : ℤ} {d a b c : ℕ} (hd : IsNorm k d)
    (h : Solves k a b c) : Solves k (d * a) b c := by
  obtain ⟨u, v, hu⟩ := hd
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx⟩ := h
  refine ⟨x₁, y₁, u * x₂ - k * v * y₂, u * y₂ + v * x₂,
    u * x₃ - k * v * y₃, u * y₃ + v * x₃, ?_⟩
  rw [norm_mul, norm_mul, hu, Nat.cast_mul]
  linear_combination (d : ℤ) * hx

private theorem restore_shared_pair {k : ℤ} {u v w : ℕ} (p : ℕ)
    (h : Solves k u v (p * w)) : Solves k (p * u) (p * v) w := by
  obtain ⟨x, y, z, t, e, f, he⟩ := h
  refine ⟨x, y, z, t, (p : ℤ) * e, (p : ℤ) * f, ?_⟩
  unfold binaryNorm at he ⊢
  push_cast at he ⊢
  linear_combination (p : ℤ) * he

private theorem smaller_factor {a d r : ℕ} (ha : 0 < a)
    (hd : 1 < d) (h : a = d * r) : 0 < r ∧ r < a := by
  have hr : 0 < r := by
    by_contra! hz
    have hr0 : r = 0 := by omega
    simp [hr0] at h
    omega
  have hlt : 1 * r < d * r := Nat.mul_lt_mul_of_pos_right hd hr
  exact ⟨hr, by simpa [h] using hlt⟩

private theorem primitive_squarefree {k : ℤ} {a : ℕ} (h : NormPrimitive k a) :
    Squarefree a := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hp2 : 1 < p * p := by
    have hl := Nat.mul_lt_mul_of_pos_right hp.one_lt hp.pos
    exact hp.one_lt.trans (by simpa only [one_mul] using hl)
  exact h (p * p) hp2 hd (norm_square k p)

private def LocalRoots (a b c : ℕ) : Prop :=
  ∃ r s t : ℤ, (a : ℤ) ∣ b * r^2 + c ∧ (b : ℤ) ∣ c * s^2 + a ∧
    (c : ℤ) ∣ a * t^2 + b

/-- Minkowski's three-dimensional short-vector estimate for a cyclic congruence lattice.
Its index is at most abc, and the ellipsoid has volume (8*sqrt 2*pi/3)*abc. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ r s t : ℤ,
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : ℤ) ∣ y - r*z ∧ (b : ℤ) ∣ z - s*x ∧ (c : ℤ) ∣ x - t*y ∧
      (a : ℤ)*x^2 + b*y^2 + c*z^2 < 2*(a*b*c : ℤ)

/-- Only triples failing at least one of the explicit local quadratic-residue tests remain. -/
def H2 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c →
    Squarefree a → Squarefree b → Squarefree c →
    NormPrimitive k a → NormPrimitive k b → NormPrimitive k c →
    a.Coprime b → b.Coprime c → c.Coprime a → NoNormPair k a b c →
    ¬ LocalRoots a b c → Solves k a b c

section Auxiliary

private theorem weight_dvd {a b c r x y z : ℤ} (hroot : a ∣ b*r^2+c)
    (hline : a ∣ y-r*z) : a ∣ a*x^2+b*y^2+c*z^2 := by
  obtain ⟨u, hu⟩ := hroot
  obtain ⟨v, hv⟩ := hline
  refine ⟨x^2+b*v*(y+r*z)+u*z^2, ?_⟩
  linear_combination b*(y+r*z)*hv + z^2*hu

private theorem axial_solution (short : H1) {k : ℤ} {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b)
    (hbc : b.Coprime c) (hca : c.Coprime a) (roots : LocalRoots a b c) : Solves k a b c := by
  obtain ⟨r,s,t,hr,hs,ht⟩ := roots
  obtain ⟨x,y,z,hn,h₁,h₂,h₃,small⟩ := short a b c ha hb hc r s t
  let Q : ℤ := a*x^2+b*y^2+c*z^2
  have d₁ : (a : ℤ) ∣ Q := weight_dvd hr h₁
  have d₂ : (b : ℤ) ∣ Q := by
    simpa only [Q, add_assoc, add_comm, add_left_comm] using weight_dvd (x := y) hs h₂
  have d₃ : (c : ℤ) ∣ Q := by
    simpa only [Q, add_assoc, add_comm, add_left_comm] using weight_dvd (x := z) ht h₃
  obtain ⟨m, hm⟩ := ((hca.symm.isCoprime.mul_left hbc.isCoprime).mul_dvd
    (hab.isCoprime.mul_dvd d₁ d₂) d₃)
  have hap : (0 : ℤ) < a := by exact_mod_cast ha
  have hbp : (0 : ℤ) < b := by exact_mod_cast hb
  have hcp : (0 : ℤ) < c := by exact_mod_cast hc
  have prodpos : (0 : ℤ) < (a:ℤ)*b*c := by positivity
  have pos : 0 < Q := by
    dsimp [Q]
    rcases hn with hx | hy | hz
    · have := sq_pos_of_ne_zero hx; positivity
    · have := sq_pos_of_ne_zero hy; positivity
    · have := sq_pos_of_ne_zero hz; positivity
  change Q < 2*((a:ℤ)*b*c) at small
  have mpos : 0 < m := by
    by_contra! hn
    linarith only [hm, pos, mul_nonpos_of_nonneg_of_nonpos prodpos.le hn]
  have mlt : m < 2 := by
    by_contra! hn
    nlinarith only [hm, small, mul_le_mul_of_nonneg_left hn prodpos.le]
  have meq : m=1 := by omega
  refine ⟨x,0,y,0,z,0,?_⟩
  simpa [binaryNorm, Q, meq] using hm

end Auxiliary

theorem main : H1 → H2 → type_of% @OMA.S_mo_250801.main := by
  intro h1 h2 k hk
  have aux : ∀ N a b c : ℕ, a * b * c = N → 0 < a → 0 < b → 0 < c →
      Solves k a b c := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b c hsum ha hb hc
      by_contra bad
      have primitive_first {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
          (hs : x * y * z = N) (hbad : ¬ Solves k x y z) : NormPrimitive k x := by
        rintro d hd ⟨r, hr⟩ hnorm
        obtain ⟨hrpos, hrlt⟩ := smaller_factor hx hd hr
        have small := ih (r * y * z) (by rw [← hs]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hrlt hy) hz) r y z rfl hrpos hy hz
        apply hbad
        rw [hr]
        exact restore_norm_factor hnorm small
      have pa := primitive_first ha hb hc hsum bad
      have pb := primitive_first hb hc ha (by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsum) (fun h => bad (rotate (rotate h)))
      have pc := primitive_first hc ha hb (by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsum) (fun h => bad (rotate h))
      have coprime_first_two {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
          (hs : x * y * z = N) (hbad : ¬ Solves k x y z) : x.Coprime y := by
        by_contra hn
        obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
        obtain ⟨u, hu⟩ := hpx
        obtain ⟨v, hv⟩ := hpy
        obtain ⟨huPos, _⟩ := smaller_factor hx hp.one_lt hu
        obtain ⟨hvPos, _⟩ := smaller_factor hy hp.one_lt hv
        have hpz : 0 < p * z := Nat.mul_pos hp.pos hz
        have hprod : N = p * (u * v * (p * z)) := by rw [←hs, hu, hv]; ring
        have ltN : u * v * (p * z) < N := by
          rw [hprod]
          simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt
            (Nat.mul_pos (Nat.mul_pos huPos hvPos) hpz)
        have solv := ih _ ltN u v (p * z) rfl huPos hvPos hpz
        apply hbad
        rw [hu, hv]
        exact restore_shared_pair p solv
      have cab := coprime_first_two ha hb hc hsum bad
      have cbc := coprime_first_two hb hc ha (by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsum)
        (fun h => bad (rotate (rotate h)))
      have cca := coprime_first_two hc ha hb (by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsum)
        (fun h => bad (rotate h))
      have pairs : NoNormPair k a b c := by
        refine ⟨fun h => bad (third_of_product h), fun h => bad (first_of_product h), ?_⟩
        intro hn
        exact bad (rotate (third_of_product (a := c) (b := a) (c := b) hn))
      by_cases roots : LocalRoots a b c
      · exact bad (axial_solution h1 ha hb hc cab cbc cca roots)
      · exact bad (h2 k hk a b c ha hb hc
          (primitive_squarefree pa) (primitive_squarefree pb) (primitive_squarefree pc)
          pa pb pc cab cbc cca pairs roots)
  intro a b c ha hb hc
  have hapos : 0 < a.toNat := by omega
  have hbpos : 0 < b.toNat := by omega
  have hcpos : 0 < c.toNat := by omega
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx⟩ :=
    aux (a.toNat * b.toNat * c.toNat) a.toNat b.toNat c.toNat rfl hapos hbpos hcpos
  refine ⟨![x₁, y₁, x₂, y₂, x₃, y₃], ?_⟩
  simpa [binaryNorm, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le,
    Int.toNat_of_nonneg hc.le] using hx

end OMA.R_mo_250801_R2
