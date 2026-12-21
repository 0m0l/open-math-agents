import OMAStatements.S_oeis_a308247
import Mathlib

/-!
Reduction of the six proposed smooth differences of Esteban Crespi de Valldaura.
Credit: @evelyn-pearce3 with OpenAI Codex. The seventh case has a complete
separate kernel proof. For the later cases, H2 asks only for witnesses up to
a finite bound on differences coprime to every allowed prime. Scaling supplies
all other differences. H3 asks for finite modular obstructions on disjoint
prime supports. The initial residue is the product of the mandatory primes.
Closing under another multiplication by each prime covers all positive exponents.

The computational proof and reproducible checks are at
https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-/

namespace OMA.R_oeis_a308247_R1

def H1 : Prop := OMA.S_oeis_a308247.a 7 = 158857

def H2 : Prop :=
  ∀ s ∈ ([(20,681179),(24,2516509),(30,10772123),(32,51292187),(38,186323681)] :
      List (ℕ × ℕ)), ∀ d, 0 < d → d < s.2 →
    (∀ p < s.1, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers s.1, ∃ y ∈ Nat.smoothNumbers s.1, x = y+d ∧ x ≤ 4096*s.2

def H3 : Prop :=
  ∀ s ∈ ([(20,681179),(24,2516509),(30,10772123),(32,51292187),(38,186323681)] :
      List (ℕ × ℕ)),
    ∀ A B : Finset ℕ, A ⊆ s.1.primesBelow → B ⊆ s.1.primesBelow →
      A.Nonempty → Disjoint A B →
      ∃ m : ℕ, ∃ X Y : Finset ℕ, 1 < m ∧
        (∏ p ∈ A, p) % m ∈ X ∧ (∏ p ∈ B, p) % m ∈ Y ∧
        (∀ r ∈ X, ∀ p ∈ A, r*p % m ∈ X) ∧
        (∀ r ∈ Y, ∀ p ∈ B, r*p % m ∈ Y) ∧
        ∀ r ∈ Y, (r+s.2) % m ∉ X

theorem scale_witnesses {s : ℕ × ℕ} (H : H2)
    (hs : s ∈ [(20,681179),(24,2516509),(30,10772123),(32,51292187),(38,186323681)])
    (d : ℕ) : 0 < d → d < s.2 →
    ∃ x ∈ Nat.smoothNumbers s.1, ∃ y ∈ Nat.smoothNumbers s.1, x=y+d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hD
    by_cases hcop : ∀ p < s.1, Nat.Prime p → ¬ p ∣ d
    · obtain ⟨x,hx,y,hy,hh,_⟩ := H s hs d hd hD hcop
      exact ⟨x,hx,y,hy,hh⟩
    push Not at hcop
    obtain ⟨p,hpb,hp,k,rfl⟩ := hcop
    have hk : 0 < k := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hd
    have hlt : k < p*k := by nlinarith [hp.two_le, Nat.mul_le_mul_right k hp.two_le]
    obtain ⟨x,hx,y,hy,eq⟩ := ih k hlt hk (hlt.trans hD)
    have hps := Nat.mem_smoothNumbers_of_lt hp.pos hpb
    exact ⟨p*x,Nat.mul_mem_smoothNumbers hps hx,p*y,Nat.mul_mem_smoothNumbers hps hy,
      by rw [eq,Nat.mul_add]⟩

theorem append_factors {m : ℕ} {A R : Finset ℕ}
    (closed : ∀ r ∈ R, ∀ p ∈ A, r*p % m ∈ R)
    (ps : List ℕ) (z : ℕ) (hs : ∀ p ∈ ps, p ∈ A) (hz : z%m ∈ R) :
    z*ps.prod % m ∈ R := by
  induction ps generalizing z with
  | nil => simpa using hz
  | cons a l ih =>
    have hz' : z*a % m ∈ R := by simpa using closed (z%m) hz a (hs a List.mem_cons_self)
    simpa [Nat.mul_assoc] using ih (z*a) (fun p hp => hs p (List.mem_cons_of_mem _ hp)) hz'

theorem actual_residue {m x : ℕ} {R : Finset ℕ} (hx : x ≠ 0)
    (seed : (∏ p ∈ x.primeFactors, p)%m ∈ R)
    (closed : ∀ r ∈ R, ∀ p ∈ x.primeFactors, r*p%m ∈ R) : x%m ∈ R := by
  let z := ∏ p ∈ x.primeFactors, p
  obtain ⟨k,hk⟩ : z ∣ x := Nat.prod_primeFactors_dvd x
  have hk0 : k ≠ 0 := by rintro rfl; simp [hk] at hx
  have hsub (p : ℕ) (hp : p ∈ k.primeFactorsList) : p ∈ x.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
      (Nat.dvd_of_mem_primeFactorsList hp).trans (hk ▸ dvd_mul_left k z),hx⟩
  have hit := append_factors closed k.primeFactorsList z hsub seed
  simpa [Nat.prod_primeFactorsList hk0,←hk] using hit

theorem exclude {s : ℕ × ℕ} (h3 : H3)
    (hs : s ∈ [(20,681179),(24,2516509),(30,10772123),(32,51292187),(38,186323681)])
    (hpos : 0 < s.2) (hrough : ∀ p < s.1, Nat.Prime p → ¬p ∣ s.2)
    {x y : ℕ} (hx : x ∈ Nat.smoothNumbers s.1) (hy : y ∈ Nat.smoothNumbers s.1)
    (eq : x = y+s.2) : False := by
  have hx0 := (Nat.mem_smoothNumbers.mp hx).1
  have hy0 := (Nat.mem_smoothNumbers.mp hy).1
  have ax := Nat.primeFactors_subset_of_mem_smoothNumbers hx
  have ay := Nat.primeFactors_subset_of_mem_smoothNumbers hy
  have dis : Disjoint x.primeFactors y.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p px py
    have hpd := Nat.dvd_sub (Nat.mem_primeFactors.mp px).2.1 (Nat.mem_primeFactors.mp py).2.1
    exact hrough p (Nat.mem_primesBelow.mp (ax px)).1 (Nat.mem_primeFactors.mp px).1
      (by simpa [eq] using hpd)
  obtain ⟨m,X,Y,_,sx,sy,cx,cy,sep⟩ :=
    h3 s hs _ _ ax ay (Nat.nonempty_primeFactors.mpr (by omega)) dis
  have hxm := actual_residue hx0 sx cx
  have hym := actual_residue hy0 sy cy
  have hnot := sep (y%m) hym
  exact hnot (by simpa [eq,Nat.mod_add_mod] using hxm)

theorem component {s : ℕ × ℕ} {idx : ℕ} (h2 : H2) (h3 : H3)
    (hs : s ∈ [(20,681179),(24,2516509),(30,10772123),(32,51292187),(38,186323681)])
    (nth : Nat.nth Nat.Prime (idx-1) + 1 = s.1)
    (hd : 0 < s.2) (hr : ∀ p < s.1, Nat.Prime p → ¬p ∣ s.2) :
    OMA.S_oeis_a308247.a idx = s.2 := by
  unfold OMA.S_oeis_a308247.a
  rw [nth]
  apply IsLeast.csInf_eq
  refine ⟨⟨hd,?_⟩,?_⟩
  · rintro ⟨x,hx,y,hy,he⟩
    exact exclude h3 hs hd hr hx hy he
  · intro d hmem
    exact le_of_not_gt fun h => hmem.2 (scale_witnesses h2 hs d hmem.1 h)

theorem prime_at {k p : ℕ} (hc : Nat.count Nat.Prime p = k) (hp : Nat.Prime p) :
    Nat.nth Nat.Prime k = p := hc ▸ Nat.nth_count hp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a308247.main := by
  intro h1 h2 h3
  refine ⟨h1,?_,?_,?_,?_,?_⟩
  · apply component (s := (20,681179)) h2 h3
    · decide
    · rw [show Nat.nth Nat.Prime (8-1) = 19 from prime_at (by decide +kernel) (by decide)]
    · decide
    · intro p hp; change p < 20 at hp; interval_cases p <;> decide +kernel
  · apply component (s := (24,2516509)) h2 h3
    · decide
    · rw [show Nat.nth Nat.Prime (9-1) = 23 from prime_at (by decide +kernel) (by decide)]
    · decide
    · intro p hp; change p < 24 at hp; interval_cases p <;> decide +kernel
  · apply component (s := (30,10772123)) h2 h3
    · decide
    · rw [show Nat.nth Nat.Prime (10-1) = 29 from prime_at (by decide +kernel) (by decide)]
    · decide
    · intro p hp; change p < 30 at hp; interval_cases p <;> decide +kernel
  · apply component (s := (32,51292187)) h2 h3
    · decide
    · rw [show Nat.nth Nat.Prime (11-1) = 31 from prime_at (by decide +kernel) (by decide)]
    · decide
    · intro p hp; change p < 32 at hp; interval_cases p <;> decide +kernel
  · apply component (s := (38,186323681)) h2 h3
    · decide
    · rw [show Nat.nth Nat.Prime (12-1) = 37 from prime_at (by decide +kernel) (by decide)]
    · decide
    · intro p hp; change p < 38 at hp; interval_cases p <;> decide +kernel

end OMA.R_oeis_a308247_R1
