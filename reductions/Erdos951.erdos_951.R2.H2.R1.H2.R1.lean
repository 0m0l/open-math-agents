import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1

/-!
# Missing ordinary primes in a separated multiplicative semigroup

Credit: @connoranderson.

If the missing primes have finite reciprocal sum then every element above
one is an integer. We sieve the lattice strip 0 < x n - m < 1 for a power
x of a nonintegral element. An initial congruence handles finitely many
primes. Almost-periods count intermediate prime divisors relative to the
size of the strip. An ordinary divisor count suffices beyond a second cutoff.
-/

open Filter Finset
open scoped Nat.Prime

namespace OMA.R_Erdos951_erdos_951_R2_H2_R1_H2_R1

private theorem recover_index {p i j : ℕ} (hp : p.Prime) (hi : i < p) (hj : j < p)
    {a b c : ℤ} (ha : (p:ℤ) ∣ a) (hb : (p:ℤ) ∣ b) (hc : ¬(p:ℤ) ∣ c)
    (he : a + i*c = b + j*c) : i = j := by
  have h : (p:ℤ) ∣ ((i:ℤ)-j)*c := by
    rw [sub_mul, show (i:ℤ)*c - j*c = b - a by linarith]
    exact dvd_sub hb ha
  have hm := Int.modEq_iff_dvd.mpr
    (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_right hc)
  change (j:ℤ) % p = (i:ℤ) % p at hm
  rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm
  omega

/-- Count one coordinate on the side of the strip where the shift points inward. -/
private theorem pack_shifts (A S : Finset (ℤ × ℤ)) {p : ℕ} (hp : p.Prime)
    (f : ℤ × ℤ → ℤ) (hf : f = Prod.fst ∨ f = Prod.snd)
    (s t : ℤ) (hc : ¬(p:ℤ) ∣ f (s,t)) (hb : ∀ z ∈ A, (p:ℤ) ∣ f z)
    (hm : ∀ z ∈ A, ∀ i : ℕ, i < p → (z.1 + i*s, z.2 + i*t) ∈ S) :
    A.card * p ≤ S.card := by
  rw [← card_range p, ← card_product]
  apply card_le_card_of_injOn (fun u : (ℤ × ℤ) × ℕ =>
    (u.1.1 + u.2*s, u.1.2 + u.2*t))
  · rintro ⟨z,i⟩ hu
    obtain ⟨hz,hi⟩ := mem_product.mp hu
    exact hm z hz i (mem_range.mp hi)
  rintro ⟨z,i⟩ hu ⟨w,j⟩ hv he
  obtain ⟨hz,hi⟩ := mem_product.mp hu
  obtain ⟨hw,hj⟩ := mem_product.mp hv
  have hij : i = j := by
    apply recover_index hp (mem_range.mp hi) (mem_range.mp hj) (hb z hz) (hb w hw) hc
    rcases hf with rfl|rfl
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  subst j
  simpa [Prod.ext_iff] using he

private theorem shifted_mem {x : ℝ} {d N C p : ℕ} {z : ℤ × ℤ} {s t : ℤ}
    (hn : (C:ℤ) < z.1) (hN : z.1 + C ≤ N)
    (hd : (d:ℤ) ∣ z.1-1) (he : (d:ℤ) ∣ z.2-1)
    (hs : (d:ℤ) ∣ s) (ht : (d:ℤ) ∣ t)
    (hC : p*s.natAbs ≤ C) (i : ℕ) (hi : i < p)
    (hlo : 0 < x*z.1 - z.2 + i*(x*s-t))
    (hhi : x*z.1 - z.2 + i*(x*s-t) < 1) :
    0 < z.1 + i*s ∧ z.1 + i*s ≤ (N:ℤ) ∧
    (d:ℤ) ∣ z.1 + i*s - 1 ∧ (d:ℤ) ∣ z.2 + i*t - 1 ∧
    0 < x*((z.1 + i*s : ℤ):ℝ) - ((z.2 + i*t : ℤ):ℝ) ∧
    x*((z.1 + i*s : ℤ):ℝ) - ((z.2 + i*t : ℤ):ℝ) < 1 := by
  have hb : ((i:ℤ)*s).natAbs ≤ C := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right _ hi.le).trans hC
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [add_sub_right_comm]
    exact dvd_add hd (dvd_mul_of_dvd_right hs _)
  · rw [add_sub_right_comm]
    exact dvd_add he (dvd_mul_of_dvd_right ht _)
  · push_cast
    linarith
  · push_cast
    linarith

private theorem pack_prime {x : ℝ} {d N C p : ℕ} {S A : Finset (ℤ × ℤ)}
    (hS : ∀ z : ℤ × ℤ, z ∈ S ↔ 0 < z.1 ∧ z.1 ≤ (N:ℤ) ∧
      (d:ℤ) ∣ z.1-1 ∧ (d:ℤ) ∣ z.2-1 ∧ 0 < x*z.1-z.2 ∧ x*z.1-z.2 < 1)
    (hA : ∀ z ∈ A, z ∈ S ∧ (C:ℤ) < z.1 ∧ z.1 + C ≤ N)
    (hp : p.Prime) (f : ℤ × ℤ → ℤ) (hf : f = Prod.fst ∨ f = Prod.snd)
    (s t : ℤ) (hs : (d:ℤ) ∣ s) (ht : (d:ℤ) ∣ t)
    (hc : ¬(p:ℤ) ∣ f (s,t)) (hC : p*s.natAbs ≤ C)
    (hlo : 0 ≤ x*s-t) (hhi : (p:ℝ)*(x*s-t) < 1/2) :
    ((A.filter fun z => (p:ℤ) ∣ f z).card : ℝ) ≤ 2*S.card*(p:ℝ)⁻¹ := by
  classical
  let D := A.filter fun z => (p:ℤ) ∣ f z
  let L (z : ℤ × ℤ) := x*z.1-z.2 ≤ 1/2
  have hsmall (i : ℕ) (hi : i < p) : 0 ≤ (i:ℝ)*(x*s-t) ∧ (i:ℝ)*(x*s-t) < 1/2 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hlo, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hlo) hhi⟩
  have h1 : (D.filter L).card*p ≤ S.card := by
    apply pack_shifts _ _ hp f hf s t hc (fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2)
    intro z hz i hi
    obtain ⟨hd,hl⟩ := mem_filter.mp hz
    obtain ⟨hm,hn,hN⟩ := hA z (mem_filter.mp hd).1
    obtain ⟨_,_,h1,h2,h3,_⟩ := (hS z).mp hm
    change x*z.1-z.2 ≤ 1/2 at hl
    exact (hS _).mpr (shifted_mem hn hN h1 h2 hs ht hC i hi
      (by linarith [(hsmall i hi).1]) (by linarith [(hsmall i hi).2]))
  have h2 : (D.filter fun z => ¬L z).card*p ≤ S.card := by
    have hneg : ¬(p:ℤ) ∣ f (-s,-t) := by rcases hf with rfl|rfl <;> simpa using hc
    apply pack_shifts _ _ hp f hf (-s) (-t) hneg (fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2)
    intro z hz i hi
    obtain ⟨hd,hl⟩ := mem_filter.mp hz
    obtain ⟨hm,hn,hN⟩ := hA z (mem_filter.mp hd).1
    obtain ⟨_,_,h1,h2,_,h4⟩ := (hS z).mp hm
    change ¬x*z.1-z.2 ≤ 1/2 at hl
    apply (hS _).mpr
    refine shifted_mem hn hN h1 h2 (dvd_neg.mpr hs) (dvd_neg.mpr ht) (by simpa using hC) i hi ?_ ?_
    · push_cast
      linarith [(hsmall i hi).2]
    · push_cast
      linarith [(hsmall i hi).1]
  have h : D.card * p ≤ 2*S.card := by
    rw [← card_filter_add_card_filter_not L, add_mul, two_mul]
    exact Nat.add_le_add h1 h2
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
  exact_mod_cast h

private theorem tail_prime {A : Finset (ℤ × ℤ)} {p B : ℕ} (hp : p.Prime)
    (f : ℤ × ℤ → ℤ) (hinj : Set.InjOn f ↑A)
    (hb : ∀ z ∈ A, 0 < f z ∧ f z ≤ (B:ℤ)) :
    ((A.filter fun z => (p:ℤ) ∣ f z).card : ℝ) ≤ B*(p:ℝ)⁻¹ := by
  have hf (z) (hz : z ∈ A.filter fun z => (p:ℤ) ∣ f z) :
      0 < (f z).toNat ∧ (f z).toNat ≤ B ∧ p ∣ (f z).toNat := by
    obtain ⟨hz',hpz⟩ := mem_filter.mp hz
    have := hb z hz'
    refine ⟨by omega, by omega, Int.natCast_dvd_natCast.mp ?_⟩
    rwa [Int.toNat_of_nonneg this.1.le]
  have h : (A.filter fun z => (p:ℤ) ∣ f z).card ≤ (Icc 1 (B/p)).card := by
    apply card_le_card_of_injOn (fun z => (f z).toNat / p)
    · intro z hz
      obtain ⟨h0,hB,hd⟩ := hf z hz
      apply mem_Icc.mpr
      refine ⟨?_, Nat.div_le_div_right hB⟩
      rw [Nat.le_div_iff_mul_le hp.pos, one_mul]
      exact Nat.le_of_dvd h0 hd
    intro z hz w hw he
    have ee := congrArg (· * p) he
    change (f z).toNat / p * p = (f w).toNat / p * p at ee
    rw [Nat.div_mul_cancel (hf z hz).2.2, Nat.div_mul_cancel (hf w hw).2.2] at ee
    have hz' := (mem_filter.mp hz).1
    have hw' := (mem_filter.mp hw).1
    exact hinj hz' hw' (by have := hb z hz'; have := hb w hw'; omega)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le hp.pos).mp h

private theorem strip_inj {x : ℝ} (hx : 1 < x) {S : Finset (ℤ × ℤ)}
    (hS : ∀ z ∈ S, 0 < x*z.1-z.2 ∧ x*z.1-z.2 < 1) :
    Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) ∧ Set.InjOn Prod.snd (S : Set (ℤ × ℤ)) := by
  have mono (z w : ℤ × ℤ) (hz : z ∈ S) (hw : w ∈ S) (hl : z.1 < w.1) : z.2 < w.2 := by
    have hle : (z.1:ℝ)+1 ≤ w.1 := by exact_mod_cast Int.add_one_le_of_lt hl
    have := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ x)
    exact_mod_cast (show (z.2:ℝ) < w.2 by linarith [(hS z hz).1, (hS w hw).2])
  have hf : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) := by
    intro z hz w hw he
    apply Prod.ext he
    have hf (u) (hu : u ∈ S) : ⌊x*u.1⌋ = u.2 :=
      Int.floor_eq_iff.mpr ⟨by linarith [(hS u hu).1], by linarith [(hS u hu).2]⟩
    rw [← hf z hz, ← hf w hw, he]
  refine ⟨hf, fun z hz w hw he => hf hz hw ?_⟩
  exact le_antisymm (le_of_not_gt fun h => (mono w z hw hz h).ne he.symm)
    (le_of_not_gt fun h => (mono z w hz hw h).ne he)

/-- A single point of the open strip supplies linearly many positive points.
Subtract the first index in a large fractional-part bin from all its other indices. -/
private theorem many_points {x : ℝ} {d : ℕ} (hd : 0 < d)
    {a b : ℤ} (ha : (d:ℤ) ∣ a-1) (hb : (d:ℤ) ∣ b-1)
    (h0 : 0 < x*a-b) (h1 : x*a-b < 1) :
    ∃ L : ℕ, 0 < L ∧ ∀ t : ℕ, 0 < t →
      ∀ S : Finset (ℤ × ℤ), (∀ z : ℤ × ℤ, z ∈ S ↔ 0 < z.1 ∧ z.1 ≤ ((L*t:ℕ):ℤ) ∧
        (d:ℤ) ∣ z.1-1 ∧ (d:ℤ) ∣ z.2-1 ∧ 0 < x*z.1-z.2 ∧ x*z.1-z.2 < 1) →
        t ≤ S.card := by
  let ε := min (x*a-b) (1-(x*a-b))
  have hε : 0 < ε := lt_min h0 (by linarith)
  obtain ⟨R,hr⟩ := exists_nat_gt ((d:ℝ)/ε)
  have hr' := (div_lt_iff₀ hε).mp hr
  have hr0 : (0:ℝ) < R := lt_trans (by positivity) hr
  let q := a.natAbs + 1
  let K := d*q
  have hK : a.natAbs < K := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left q hd)
  have hkp : 0 < K := by omega
  refine ⟨K*(R+2), by positivity, ?_⟩
  intro t ht S hS
  let y (i : ℕ) := x*q*i
  let f (i : ℕ) := ⌊(R:ℝ)*Int.fract (y i)⌋
  let M := R*t + 1
  have hmap : ∀ i ∈ range M, f i ∈ Ico 0 (R:ℤ) := by
    intro i _
    exact mem_Ico.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg hr0.le (Int.fract_nonneg _)),
      Int.floor_lt.mpr (by push_cast; simpa using (mul_lt_mul_of_pos_left
        (Int.fract_lt_one (y i)) hr0))⟩
  obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap
    (n:=t) (by simp [Int.card_Ico, M])
  let F := (range M).filter fun i => f i = c
  change t < F.card at hc
  obtain ⟨j,hj,hmin⟩ := exists_min_image F id (card_pos.mp (by omega))
  let g (i : ℕ) := (a+(K:ℤ)*((i:ℤ)-j), b+(d:ℤ)*(⌊y i⌋-⌊y j⌋))
  have hbound : (F.erase j).card ≤ S.card := by
    apply card_le_card_of_injOn g
    · intro i hi
      obtain ⟨hne,hif⟩ := mem_erase.mp hi
      have hji : j < i := lt_of_le_of_ne (hmin i hif) (Ne.symm hne)
      obtain ⟨hiM,hic⟩ := mem_filter.mp hif
      have hi' := mem_range.mp hiM
      have hk : (0:ℤ) < K := by omega
      apply (hS _).mpr
      dsimp [g]
      have hlow : (K:ℤ) * 1 ≤ K*((i:ℤ)-j) :=
        mul_le_mul_of_nonneg_left (by omega) hk.le
      have hhigh : (K:ℤ)*((i:ℤ)-j) ≤ K*((R:ℤ)+2)*t-K := by
        rw [mul_assoc, ← mul_sub_one]
        apply mul_le_mul_of_nonneg_left _ hk.le
        simp only [M] at hi'
        rw [add_mul]
        omega
      have hcj := (mem_filter.mp hj).2
      have hbin (l : ℕ) (hl : f l = c) :
          (c:ℝ) ≤ R*Int.fract (y l) ∧ R*Int.fract (y l) < c+1 :=
        Int.floor_eq_iff.mp hl
      have hdiff : -ε < d*(Int.fract (y i)-Int.fract (y j)) ∧
          d*(Int.fract (y i)-Int.fract (y j)) < ε := by
        obtain ⟨hi1,hi2⟩ := hbin i hic
        obtain ⟨hj1,hj2⟩ := hbin j hcj
        have hdp : (0:ℝ) < d := by positivity
        constructor
        · apply lt_of_mul_lt_mul_left _ hr0.le
          linarith [mul_lt_mul_of_pos_left (show R*Int.fract (y j) < R*Int.fract (y i)+1 by linarith) hdp]
        · apply lt_of_mul_lt_mul_left _ hr0.le
          linarith [mul_lt_mul_of_pos_left (show R*Int.fract (y i) < R*Int.fract (y j)+1 by linarith) hdp]
      have heq : x*((a+K*((i:ℤ)-j):ℤ):ℝ) - ((b+d*(⌊y i⌋-⌊y j⌋):ℤ):ℝ) =
          x*a-b+d*(Int.fract (y i)-Int.fract (y j)) := by
        simp only [K, Int.fract, y]
        push_cast
        ring
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [add_sub_right_comm]
        exact dvd_add ha (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_right d q)) _)
      · rw [add_sub_right_comm]
        exact dvd_add hb (dvd_mul_right _ _)
      · rw [heq]
        linarith [hdiff.1, show ε ≤ x*a-b from min_le_left _ _]
      · rw [heq]
        linarith [hdiff.2, show ε ≤ 1-(x*a-b) from min_le_right _ _]
    intro i _ j' _ he
    have h := congrArg Prod.fst he
    simp only [g, add_right_inj, mul_right_inj' (show (K:ℤ) ≠ 0 by omega)] at h
    omega
  rw [card_erase_of_mem hj] at hbound
  omega

private theorem inner_size {S : Finset (ℤ × ℤ)} {N C : ℕ}
    (h : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)))
    (hn : ∀ z ∈ S, 0 < z.1 ∧ z.1 ≤ (N:ℤ)) :
    S.card ≤ (S.filter fun z => (C:ℤ) < z.1 ∧ z.1 + (C:ℤ) ≤ (N:ℤ)).card + 2*C := by
  let L (z : ℤ × ℤ) := (C:ℤ) < z.1 ∧ z.1 + (C:ℤ) ≤ (N:ℤ)
  have h' : (S.filter fun z => ¬L z).card ≤
      ((Icc 1 (C:ℤ)) ∪ (Ioc ((N:ℤ)-C) N)).card := by
    apply card_le_card_of_injOn Prod.fst _ (h.mono (filter_subset _ _))
    intro z hz
    obtain ⟨hm,hL⟩ := mem_filter.mp hz
    obtain ⟨hl,hu⟩ := hn z hm
    simp only [L] at hL
    simp only [SetLike.mem_coe, mem_union, mem_Icc, mem_Ioc]
    omega
  have h'' := h'.trans (card_union_le _ _)
  rw [Int.card_Icc, Int.card_Ioc] at h''
  have := card_filter_add_card_filter_not (s:=S) L
  change S.card ≤ (S.filter L).card + 2*C
  omega

private theorem cover_estimate {A : Finset (ℤ × ℤ)} {Q : Finset ℕ} {D : ℝ}
    (f : ℤ × ℤ → ℤ) (hQ : ∀ p ∈ Q, ((A.filter fun z => (p:ℤ) ∣ f z).card:ℝ) ≤ D*(p:ℝ)⁻¹) :
    ((Q.biUnion fun p => A.filter fun z => (p:ℤ) ∣ f z).card:ℝ) ≤ D * ∑ p ∈ Q, (p:ℝ)⁻¹ := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum hQ)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

private theorem sieve_bound {A : Finset (ℤ × ℤ)} {Q R : Finset ℕ} {D E : ℝ}
    (hc : ∀ z ∈ A, ∃ p ∈ Q ∪ R, (p:ℤ) ∣ z.1 ∨ (p:ℤ) ∣ z.2)
    (hQ : ∀ f : ℤ × ℤ → ℤ, f = Prod.fst ∨ f = Prod.snd →
      ∀ p ∈ Q, ((A.filter fun z => (p:ℤ) ∣ f z).card:ℝ) ≤ D*(p:ℝ)⁻¹)
    (hR : ∀ f : ℤ × ℤ → ℤ, f = Prod.fst ∨ f = Prod.snd →
      ∀ p ∈ R, ((A.filter fun z => (p:ℤ) ∣ f z).card:ℝ) ≤ E*(p:ℝ)⁻¹) :
    (A.card:ℝ) ≤ 2*(D * ∑ p ∈ Q, (p:ℝ)⁻¹) + 2*(E * ∑ p ∈ R, (p:ℝ)⁻¹) := by
  let B (U : Finset ℕ) (f : ℤ × ℤ → ℤ) :=
    U.biUnion fun p => A.filter fun z => (p:ℤ) ∣ f z
  have hsub : A ⊆ (B Q Prod.fst ∪ B Q Prod.snd) ∪ (B R Prod.fst ∪ B R Prod.snd) := by
    intro z hz
    obtain ⟨p,hp,he⟩ := hc z hz
    simp only [B, mem_union, mem_biUnion, mem_filter]
    rcases mem_union.mp hp with hp|hp <;> rcases he with he|he
    · exact Or.inl (Or.inl ⟨p,hp,hz,he⟩)
    · exact Or.inl (Or.inr ⟨p,hp,hz,he⟩)
    · exact Or.inr (Or.inl ⟨p,hp,hz,he⟩)
    · exact Or.inr (Or.inr ⟨p,hp,hz,he⟩)
  have hbound := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
  rw [two_mul, two_mul]
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr hbound) ?_
  push_cast
  exact add_le_add (add_le_add (cover_estimate _ (hQ _ (.inl rfl)))
    (cover_estimate _ (hQ _ (.inr rfl)))) (add_le_add (cover_estimate _ (hR _ (.inl rfl)))
    (cover_estimate _ (hR _ (.inr rfl))))

private theorem strip_exists (N d : ℕ) (x : ℝ) :
    ∃ S : Finset (ℤ × ℤ), ∀ z : ℤ × ℤ, z ∈ S ↔ 0 < z.1 ∧ z.1 ≤ (N:ℤ) ∧
      (d:ℤ) ∣ z.1-1 ∧ (d:ℤ) ∣ z.2-1 ∧ 0 < x*z.1-z.2 ∧ x*z.1-z.2 < 1 := by
  classical
  let T := (Ioc (0:ℤ) (N:ℤ)).image fun n : ℤ => (n,⌊x*n⌋)
  refine ⟨T.filter (fun z => (d:ℤ) ∣ z.1-1 ∧ (d:ℤ) ∣ z.2-1 ∧
    0 < x*z.1-z.2 ∧ x*z.1-z.2 < 1), ?_⟩
  intro z
  rw [mem_filter]
  constructor
  · rintro ⟨hz,hm⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2,hm⟩
  · rintro ⟨hl,hu,hv⟩
    refine ⟨mem_image.mpr ⟨z.1,mem_Ioc.mpr ⟨hl,hu⟩,Prod.ext rfl ?_⟩,hv⟩
    exact Int.floor_eq_iff.mpr ⟨by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩

private theorem small_tail {P : Set ℕ}
    (h : Summable (P.indicator fun n : ℕ => (n:ℝ)⁻¹)) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset ℕ, ∀ U : Finset ℕ, (∀ p ∈ U, p ∈ P ∧ p ∉ F) →
      ∑ p ∈ U, (p:ℝ)⁻¹ < ε := by
  obtain ⟨F,hF⟩ := summable_iff_vanishing_norm.mp h ε he
  refine ⟨F,fun U hU => ?_⟩
  have h' := hF U (Finset.disjoint_left.mpr fun _ hp => (hU _ hp).2)
  rw [Real.norm_eq_abs] at h'
  refine lt_of_eq_of_lt ?_ (lt_of_le_of_lt (le_abs_self _) h')
  exact sum_congr rfl fun p hp => (Set.indicator_of_mem (hU p hp).1 (fun n : ℕ => (n:ℝ)⁻¹)).symm

private theorem point_bounds {S : Finset (ℤ × ℤ)} {B N : ℕ} {x : ℝ}
    (hx : 1 < x) (hB : x < B)
    (h : ∀ z ∈ S, 0 < z.1 ∧ z.1 ≤ (N:ℤ) ∧ 0 < x*z.1-z.2 ∧ x*z.1-z.2 < 1)
    (f : ℤ × ℤ → ℤ) (hf : f = Prod.fst ∨ f = Prod.snd) :
    ∀ z ∈ S, 0 < f z ∧ f z ≤ ((B*N:ℕ):ℤ) := by
  intro z hz
  obtain ⟨h0,hn,hl,hu⟩ := h z hz
  have hp : (1:ℝ) ≤ z.1 := by exact_mod_cast (show (1:ℤ) ≤ z.1 by omega)
  have h1 : (1:ℝ) < x*z.1 := hx.trans_le (le_mul_of_one_le_right (by linarith) hp)
  have h2 := mul_le_mul hB.le (show (z.1:ℝ) ≤ N by exact_mod_cast hn)
    (by linarith : 0 ≤ (z.1:ℝ)) (by positivity)
  rcases hf with rfl|rfl
  · exact ⟨h0,by exact_mod_cast (show (z.1:ℝ) ≤ B*N by
      linarith [mul_le_mul_of_nonneg_right hx.le (show (0:ℝ) ≤ z.1 by linarith)])⟩
  · exact ⟨by exact_mod_cast (show (0:ℝ) < z.2 by linarith),
      by exact_mod_cast (show (z.2:ℝ) ≤ B*N by linarith)⟩

set_option maxHeartbeats 1300000 in
/-- The first finite cutoff fixes the congruence. The second is chosen only
after the density constant is known. Shifts for the intervening primes cost
a proportion of the strip itself, independent of that density constant. -/
private theorem sift_strip {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hsum : Summable (P.indicator fun n : ℕ => (n:ℝ)⁻¹))
    {x : ℝ} (hx : 1 < x) {d : ℕ} (hd : 0 < d)
    (hdP : ∀ U : Finset ℕ, (∀ p ∈ U, p ∈ P ∧ ¬p ∣ d) → ∑ p ∈ U, (p:ℝ)⁻¹ < 1/16)
    (hinit : ∃ a b : ℤ, (d:ℤ) ∣ a-1 ∧ (d:ℤ) ∣ b-1 ∧ 0 < x*a-b ∧ x*a-b < 1)
    (hmove : ∀ p ∈ P, ¬p ∣ d → ∃ s t : ℤ, (d:ℤ) ∣ s ∧ (d:ℤ) ∣ t ∧
      ¬(p:ℤ) ∣ s ∧ ¬(p:ℤ) ∣ t ∧ 0 ≤ x*s-t ∧ (p:ℝ)*(x*s-t) < 1/2)
    (hbad : ∀ n m : ℤ, 0 < n → 0 < m → 0 < x*n-m → x*n-m < 1 →
      ∃ p ∈ P, (p:ℤ) ∣ n ∨ (p:ℤ) ∣ m) : False := by
  classical
  obtain ⟨a,b,ha,hb,hlo,hhi⟩ := hinit
  obtain ⟨L,hL,hdens⟩ := many_points hd ha hb hlo hhi
  obtain ⟨B,hB⟩ := exists_nat_gt x
  have hb0 : (0:ℝ) < B := by linarith
  obtain ⟨G,hG⟩ := small_tail hsum (1/(16*B*L)) (by positivity)
  choose! u v huv using hmove
  let C := ∑ p ∈ G, p*(u p).natAbs
  let t := 4*C+1
  let N := L*t
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨S,hS⟩ := strip_exists N d x
  have hdS := hdens t ht S hS
  let A := S.filter fun z => (C:ℤ) < z.1 ∧ z.1 + (C:ℤ) ≤ (N:ℤ)
  have hA : ∀ z ∈ A, z ∈ S ∧ (C:ℤ) < z.1 ∧ z.1 + (C:ℤ) ≤ (N:ℤ) :=
    fun _ hz => mem_filter.mp hz
  have hproj := strip_inj (S:=S) hx (fun z hz => ((hS z).mp hz).2.2.2.2)
  have hie : S.card ≤ A.card + 2*C := inner_size hproj.1 fun z hz =>
    ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩
  have hbox := point_bounds (S:=S) (N:=N) hx hB (fun z hz => by
    obtain ⟨h,h',_,_,h''⟩ := (hS z).mp hz
    exact ⟨h,h',h''⟩)
  have missing : ∀ z ∈ A, ∃ p : ℕ, (p ∈ P ∧ ¬p ∣ d) ∧ ((p:ℤ) ∣ z.1 ∨ (p:ℤ) ∣ z.2) := by
    intro z hz
    have h := (hA z hz).1
    obtain ⟨hn,_,h1,h2,h3,h4⟩ := (hS z).mp h
    obtain ⟨p,hp,hdiv⟩ := hbad _ _ hn (hbox _ (.inr rfl) z h).1 h3 h4
    refine ⟨p,⟨hp,fun hpd => ?_⟩,hdiv⟩
    have hpd' := Int.natCast_dvd_natCast.mpr hpd
    have hone : (p:ℤ) ∣ 1 := by
      rcases hdiv with hdiv|hdiv
      · simpa using dvd_sub hdiv (dvd_trans hpd' h1)
      · simpa using dvd_sub hdiv (dvd_trans hpd' h2)
    exact (Nat.prime_iff_prime_int.mp (hP p hp)).not_dvd_one hone
  choose! w hw using missing
  let U := A.image w
  let Q := U ∩ G
  let R := U \ G
  have hU (p) (hp : p ∈ U) : p ∈ P ∧ ¬p ∣ d := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (hw z hz).1
  have hcov : ∀ z ∈ A, ∃ p ∈ Q ∪ R, (p:ℤ) ∣ z.1 ∨ (p:ℤ) ∣ z.2 := by
    intro z hz
    refine ⟨w z,?_,(hw z hz).2⟩
    have hh : w z ∈ U := mem_image_of_mem _ hz
    by_cases h : w z ∈ G
    · exact mem_union_left _ (mem_inter.mpr ⟨hh,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hh,h⟩)
  have hbound : (A.card:ℝ) ≤ 2*(2*S.card * ∑ p ∈ Q, (p:ℝ)⁻¹) +
      2*(((B*N:ℕ):ℝ) * ∑ p ∈ R, (p:ℝ)⁻¹) := by
    apply sieve_bound hcov
    · intro f hf p hp
      obtain ⟨hu,hg⟩ := mem_inter.mp hp
      obtain ⟨hpP,hpd⟩ := hU p hu
      obtain ⟨hu,hv,hpu,hpv,hl,hh⟩ := huv p hpP hpd
      refine pack_prime hS hA (hP p hpP) f hf (u p) (v p) hu hv ?_ ?_ hl hh
      · rcases hf with rfl|rfl
        · exact hpu
        · exact hpv
      · exact single_le_sum (f:=fun q => q*(u q).natAbs) (fun _ _ => Nat.zero_le _) hg
    · intro f hf p hp
      have hu := hU p (mem_sdiff.mp hp).1
      refine tail_prime (hP p hu.1) _ ?_ (fun z hz => hbox f hf z (hA z hz).1)
      have hsub : (A : Set (ℤ × ℤ)) ⊆ S := fun z hz => (hA z hz).1
      rcases hf with rfl|rfl
      · exact hproj.1.mono hsub
      · exact hproj.2.mono hsub
  have hq := hdP Q fun p hp => hU p (mem_inter.mp hp).1
  have hr := hG R fun p hp => ⟨(hU p (mem_sdiff.mp hp).1).1,(mem_sdiff.mp hp).2⟩
  have hrr := (lt_div_iff₀ (by positivity : (0:ℝ) < 16*B*L)).mp hr
  have hts : (t:ℝ) ≤ S.card := by exact_mod_cast hdS
  have hsa : (S.card:ℝ) < 2*A.card := by
    exact_mod_cast (show S.card < 2*A.card by dsimp [t] at hdS; omega)
  dsimp only [N] at hbound
  push_cast at hbound
  linarith only [hts,hsa,hbound,mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_left hrr.le (Nat.cast_nonneg (α:=ℝ) t), Nat.cast_nonneg (α:=ℝ) S.card]

private theorem irrational_point {x : ℝ} (hx : Irrational x) {d : ℕ} (hd : 0 < d)
    (ε : ℝ) (he : 0 < ε) :
    ∃ a b : ℤ, (d:ℤ) ∣ a-1 ∧ (d:ℤ) ∣ b-1 ∧ 0 < x*a-b ∧ x*a-b < ε := by
  have hd' : (0:ℝ) < d := by positivity
  have h := dense_addSubgroupClosure_pair_iff.mpr
    (show Irrational (x / (1:ℝ)) by simpa)
  obtain ⟨y,hy,hlo,hhi⟩ := h.exists_between
    (show (1-x)/(d:ℝ) < (1-x+ε)/d from div_lt_div_of_pos_right (by linarith) hd')
  obtain ⟨i,j,rfl⟩ := AddSubgroup.mem_closure_pair.mp hy
  rw [div_lt_iff₀ hd'] at hlo
  rw [lt_div_iff₀ hd'] at hhi
  simp only [zsmul_eq_mul] at hlo hhi
  refine ⟨1+d*i,1+d*(-j), by simp, by simp, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem irrational_shift {x : ℝ} (hx : Irrational x) {d p : ℕ}
    (hd : 0 < d) (hp : p.Prime) (hpd : ¬p ∣ d) :
    ∃ s t : ℤ, (d:ℤ) ∣ s ∧ (d:ℤ) ∣ t ∧ ¬(p:ℤ) ∣ s ∧ ¬(p:ℤ) ∣ t ∧
      0 ≤ x*s-t ∧ (p:ℝ)*(x*s-t) < 1/2 := by
  have hp' := hp.pos
  obtain ⟨a,b,ha,hb,hlo,hhi⟩ := irrational_point hx hp' (1/(2*p*d)) (by positivity)
  have nd (n : ℤ) (hn : (p:ℤ) ∣ n-1) : ¬(p:ℤ) ∣ d*n := by
    intro h
    have hpz := Nat.prime_iff_prime_int.mp hp
    have hd' := (hpz.dvd_or_dvd h).resolve_left (mt Int.natCast_dvd_natCast.mp hpd)
    exact hpz.not_dvd_one (by simpa using dvd_sub hd' hn)
  refine ⟨d*a,d*b,dvd_mul_right _ _,dvd_mul_right _ _,nd a ha,nd b hb,?_,?_⟩
  · push_cast
    linarith [mul_pos (by positivity : (0:ℝ) < d) hlo]
  · push_cast
    linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < 2*p*d)).mp hhi]

/-- Once the reduced denominator exceeds the fixed modulus, Bézout supplies
a point of the open strip in the required residue classes. -/
private theorem rational_point (q : ℚ) {d : ℕ} (hd : 0 < d) (hv : d < q.den) :
    ∃ a b : ℤ, (d:ℤ) ∣ a-1 ∧ (d:ℤ) ∣ b-1 ∧ 0 < (q:ℝ)*a-b ∧ (q:ℝ)*a-b < 1 := by
  have hc : IsCoprime q.num (q.den:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
    exact q.reduced
  obtain ⟨r,s,he⟩ := hc
  let y := ((q.den:ℝ)-q.num)/d
  let l := ⌊y⌋+1
  have hl : y < (l:ℝ) ∧ (l:ℝ) ≤ y+1 := by
    simp only [l, Int.cast_add, Int.cast_one]
    exact ⟨Int.lt_floor_add_one _, add_le_add_left (Int.floor_le _) _⟩
  have H : ((q.den:ℝ)-q.num) < l*d :=
    (div_lt_iff₀ (by positivity : (0:ℝ) < d)).mp hl.1
  have J : ((l:ℝ)-1)*d ≤ (q.den:ℝ)-q.num :=
    (le_div_iff₀ (by positivity : (0:ℝ) < d)).mp (by change (l:ℝ)-1 ≤ y; linarith [hl.2])
  have hr : (r:ℝ)*q.num + s*q.den = 1 := by exact_mod_cast he
  have hr' := congrArg (fun z : ℝ => (d:ℝ)*l*z) hr
  have hv' : (d:ℝ) < q.den := by exact_mod_cast hv
  have hq : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨1+d*(l*r),1+d*(-l*s),by simp,by simp,?_,?_⟩ <;>
    rw [Rat.cast_def,div_mul_eq_mul_div] <;> push_cast
  · rw [sub_pos,lt_div_iff₀ hq]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hq]
    linarith

private theorem rational_shift (q : ℚ) (k : ℕ) {d p : ℕ}
    (hu : q.num.natAbs ∣ d) (hv : q.den ∣ d) (hp : p.Prime) (hpd : ¬p ∣ d) :
    ∃ s t : ℤ, (d:ℤ) ∣ s ∧ (d:ℤ) ∣ t ∧ ¬(p:ℤ) ∣ s ∧ ¬(p:ℤ) ∣ t ∧
      0 ≤ ((q^k:ℚ):ℝ)*s-t ∧ (p:ℝ)*(((q^k:ℚ):ℝ)*s-t) < 1/2 := by
  let r := q^k
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hdp : ¬ (p:ℤ) ∣ d := mt Int.natCast_dvd_natCast.mp hpd
  refine ⟨d*(r.den:ℤ),d*r.num,dvd_mul_right _ _,dvd_mul_right _ _,?_,?_,?_⟩
  · intro h
    have he := Int.natCast_dvd_natCast.mp ((hp'.dvd_or_dvd h).resolve_left hdp)
    rw [show r = q^k from rfl, Rat.den_pow] at he
    exact hpd (dvd_trans (hp.dvd_of_dvd_pow he) hv)
  · intro h
    have he := (hp'.dvd_or_dvd h).resolve_left hdp
    rw [show r = q^k from rfl, Rat.num_pow] at he
    have h' := Int.natAbs_dvd_natAbs.mpr (hp'.dvd_of_dvd_pow he)
    rw [Int.natAbs_natCast] at h'
    exact hpd (dvd_trans h' hu)
  · have eq : (r:ℝ)*((d*(r.den:ℤ):ℤ):ℝ) - ((d*r.num:ℤ):ℝ) = 0 := by
      rw [Rat.cast_def]
      push_cast
      have hn : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
      field_simp
      ring
    rw [show q^k = r by rfl, eq]
    norm_num

private theorem tail_modulus {P : Set ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (h : Summable (P.indicator fun n : ℕ => (n:ℝ)⁻¹)) (D : ℕ) (hD : 0 < D) :
    ∃ d : ℕ, 0 < d ∧ D ∣ d ∧
      ∀ U : Finset ℕ, (∀ p ∈ U, p ∈ P ∧ ¬p ∣ d) → ∑ p ∈ U, (p:ℝ)⁻¹ < 1/16 := by
  obtain ⟨F,hF⟩ := small_tail h (1/16) (by norm_num)
  let D' := ∏ p ∈ F, (if p = 0 then 1 else p)
  have hD' : 0 < D' := Finset.prod_pos fun p _ => by split <;> omega
  refine ⟨D*D',by positivity,dvd_mul_right _ _,fun U hu => hF U ?_⟩
  intro p hp
  obtain ⟨hm,hn⟩ := hu p hp
  have he := (hP p hm).ne_zero
  refine ⟨hm,fun hmem => hn (dvd_mul_of_dvd_right ?_ _)⟩
  simpa [he] using (Finset.dvd_prod_of_mem (fun i : ℕ => if i = 0 then 1 else i) hmem)

private theorem missing_factor (S : Submonoid ℝ) (n : ℤ) (hn : 0 < n)
    (h : (n:ℝ) ∉ S) : ∃ p : ℕ, (p.Prime ∧ (p:ℝ) ∉ S) ∧ (p:ℤ) ∣ n := by
  have he : (n.toNat:ℤ) = n := Int.toNat_of_nonneg hn.le
  have hprod : (n:ℝ) = ∏ p ∈ n.toNat.primeFactors, (p:ℝ)^n.toNat.factorization p := by
    have eq := Nat.prod_primeFactors_pow_factorization (show n.toNat ≠ 0 by omega)
    have hh := congrArg (fun k : ℕ => (k:ℝ)) eq
    push_cast at hh
    rw [← hh]
    exact_mod_cast he.symm
  by_contra hnone
  apply h
  rw [hprod]
  refine S.prod_mem fun p hp => S.pow_mem ?_ _
  exact by_contra fun hnp => hnone ⟨p,⟨Nat.prime_of_mem_primeFactors hp,hnp⟩,
    by simpa only [he] using Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)⟩

private theorem strip_obstruction (S : Submonoid ℝ)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ |u-v|) {x : ℝ} (hx : x ∈ S)
    (n m : ℤ) (hn : 0 < n) (hm : 0 < m) (hl : 0 < x*n-m) (hu : x*n-m < 1) :
    ∃ p ∈ {p : ℕ | p.Prime ∧ (p:ℝ) ∉ S}, (p:ℤ) ∣ n ∨ (p:ℤ) ∣ m := by
  by_cases h : (n:ℝ) ∈ S
  · have hn' : (m:ℝ) ∉ S := by
      intro h'
      have he := hsep _ (S.mul_mem hx h) _ h' (sub_pos.mp hl).ne'
      rw [abs_of_pos hl] at he
      exact hu.not_ge he
    obtain ⟨p,hp,hpm⟩ := missing_factor S m hm hn'
    exact ⟨p,hp,.inr hpm⟩
  obtain ⟨p,hp,hpn⟩ := missing_factor S n hn h
  exact ⟨p,hp,.inl hpn⟩

/-- Rigidity of a separated multiplicative submonoid omitting a set of
ordinary primes of finite reciprocal sum. -/
private theorem integral_of_summable (S : Submonoid ℝ)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ |u-v|)
    (hsum : Summable ({p : ℕ | p.Prime ∧ (p:ℝ) ∉ S}.indicator fun n : ℕ => (n:ℝ)⁻¹))
    (x : ℝ) (hx : x ∈ S) (hx1 : 1 < x) :
    ∃ n : ℕ, x = (n:ℝ) := by
  let P := {p : ℕ | p.Prime ∧ (p:ℝ) ∉ S}
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => hp.1
  by_cases hi : Irrational x
  · obtain ⟨d,hd,_,hh⟩ := tail_modulus hP hsum 1 (by decide)
    exact False.elim (sift_strip hP hsum hx1 hd hh (irrational_point hi hd 1 one_pos)
      (fun p hp hpd => irrational_shift hi hd (hP p hp) hpd) (strip_obstruction S hsep hx))
  obtain ⟨q,rfl⟩ := not_not.mp hi
  by_cases he : q.den = 1
  · have eq : (q:ℝ) = (q.num:ℝ) := by rw [Rat.cast_def,he]; simp
    have hp : 0 < q.num := by exact_mod_cast (show (0:ℝ) < q.num by linarith)
    exact ⟨q.num.toNat,eq.trans (by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm)⟩
  have hn : q ≠ 0 := by intro hh; rw [hh] at hx1; norm_num at hx1
  have hpos := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hn))
  obtain ⟨d,hd,hdq,hh⟩ := tail_modulus hP hsum (q.num.natAbs*q.den)
    (Nat.mul_pos hpos q.den_pos)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt d (show 1 < q.den by have := q.den_pos; omega)
  have hk0 : k ≠ 0 := by intro he'; rw [he',pow_zero] at hk; omega
  have hq : ((q^k:ℚ):ℝ) ∈ S := by rw [Rat.cast_pow]; exact S.pow_mem hx _
  have hq1 : 1 < ((q^k:ℚ):ℝ) := by rw [Rat.cast_pow]; exact one_lt_pow₀ hx1 hk0
  refine False.elim (sift_strip hP hsum hq1 hd hh (rational_point _ hd ?_)
    (fun p hp hpd => rational_shift q k (dvd_trans (dvd_mul_right _ _) hdq)
      (dvd_trans (dvd_mul_left _ _) hdq) (hP p hp) hpd) (strip_obstruction S hsep hq))
  rwa [Rat.den_pow]

private theorem smooth_log {N n : ℕ} (hn : n ≠ 0)
    (hf : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ N) :
    Real.log (n:ℝ) ∈ Submodule.span ℚ
      (↑((Nat.primesLE N).image fun p : ℕ => Real.log (p:ℝ)) : Set ℝ) := by
  induction n using Nat.recOnMul with
  | zero => exact False.elim (hn rfl)
  | one => simp
  | prime p hp =>
    exact Submodule.subset_span (Finset.mem_image_of_mem _
      (Nat.mem_primesLE.mpr ⟨hf p hp (dvd_refl _),hp⟩))
  | mul a b ha hb =>
    obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp hn
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast ha0) (by exact_mod_cast hb0)]
    exact Submodule.add_mem _ (ha ha0 fun p hp h => hf p hp (dvd_mul_of_dvd_left h b))
      (hb hb0 fun p hp h => hf p hp (dvd_mul_of_dvd_right h a))

private theorem large_prime {x : ℝ} {N k u v : ℕ}
    (h : Real.log x ∉ Submodule.span ℚ
      (↑((Nat.primesLE N).image fun p : ℕ => Real.log (p:ℝ)) : Set ℝ))
    (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (he : x^k = (u:ℝ)/v) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p ∣ u ∨ p ∣ v) := by
  by_contra hn
  apply h
  have hsm (p : ℕ) (hp : p.Prime) (hd : p ∣ u ∨ p ∣ v) : p ≤ N :=
    le_of_not_gt fun hlt => hn ⟨p,hp,hlt,hd⟩
  rw [← Submodule.smul_mem_iff _ (show (k:ℚ) ≠ 0 by positivity), Rat.smul_def,
    Rat.cast_natCast, ← Real.log_pow, he, Real.log_div (by positivity) (by positivity)]
  exact Submodule.sub_mem _ (smooth_log hu.ne' fun p hp hd => hsm p hp (.inl hd))
    (smooth_log hv.ne' fun p hp hd => hsm p hp (.inr hd))

/-- Every generator has a positive integral power that is rational. Only thresholds where
some generator needs a larger ordinary prime in every representation remain. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    ¬Summable ({p : ℕ | p.Prime ∧ (p:ℝ) ∉ BeurlingIntegers a}.indicator
      fun n : ℕ => (n:ℝ)⁻¹) →
    (∀ i, ∃ k u v : ℕ, 0 < k ∧ 0 < u ∧ 0 < v ∧ a i ^ k = (u:ℝ)/v) →
    ∀ᶠ y : ℚ in atTop,
      (∃ i, a i ≤ (y:ℝ) ∧ ∀ k u v : ℕ, 0 < k → 0 < u → 0 < v → a i ^ k = (u:ℝ)/v →
        ∃ p : ℕ, p.Prime ∧ ⌊(y:ℝ)⌋₊ < p ∧ (p ∣ u ∨ p ∣ v)) →
      {i : ℕ | a i ≤ (y:ℝ)}.ncard ≤ π ⌊(y:ℝ)⌋₊

/-- At least one generator has no positive integral power in the rationals.
The missing primes must again have divergent reciprocal sum. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    ¬Summable ({p : ℕ | p.Prime ∧ (p:ℝ) ∉ BeurlingIntegers a}.indicator
      fun n : ℕ => (n:ℝ)⁻¹) →
    (∃ i, ∀ k u v : ℕ, 0 < k → 0 < u → 0 < v → a i ^ k ≠ (u:ℝ)/v) →
    ∀ᶠ y : ℚ in atTop, (∃ i, a i ≤ (y:ℝ) ∧ Real.log (a i) ∉
      Submodule.span ℚ (↑((Nat.primesLE ⌊(y:ℝ)⌋₊).image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)) →
      {i : ℕ | a i ≤ (y:ℝ)}.ncard ≤ π ⌊(y:ℝ)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos951_erdos_951_R2_H2_R1.H2 := by
  classical
  intro h1 h2 a ha hm hs _
  by_cases hsum : Summable ({p : ℕ | p.Prime ∧ (p:ℝ) ∉ BeurlingIntegers a}.indicator
      fun n : ℕ => (n:ℝ)⁻¹)
  · let S : Submonoid ℝ :=
      { carrier := BeurlingIntegers a
        one_mem' := ⟨0, by simp⟩
        mul_mem' := mul_mem_beurling }
    have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y| := by
      rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ hne
      exact hs u v fun e => hne (congrArg _ e)
    apply Filter.Eventually.of_forall
    rintro y ⟨i,hi,hout⟩
    have hgt := ha.trans_le (hm.monotone (Nat.zero_le i))
    obtain ⟨n,he⟩ := integral_of_summable S hsep hsum _ (generator_mem_beurling a i) hgt
    rw [he] at hi hout hgt
    have hp : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    exact False.elim (hout (smooth_log hp.ne' fun p _ hd =>
      (Nat.le_of_dvd hp hd).trans (Nat.le_floor hi)))
  by_cases hall : ∀ i, ∃ k u v : ℕ, 0 < k ∧ 0 < u ∧ 0 < v ∧ a i ^ k = (u:ℝ)/v
  · filter_upwards [h1 a ha hm hs hsum hall] with y hy
    rintro ⟨i,hi,hout⟩
    exact hy ⟨i,hi,fun _ _ _ => large_prime hout⟩
  push Not at hall
  exact h2 a ha hm hs hsum hall

end OMA.R_Erdos951_erdos_951_R2_H2_R1_H2_R1
