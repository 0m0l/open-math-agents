import FormalConjectures.OEIS.«69191»

/-!
# A modular certificate for the prime-sum characteristic polynomial

Remove the loop at vertex zero and compute both remaining bipartite
determinants from rectangular Gram matrices. A rational factor retains its degree
modulo every prime. Independently chosen modular factorizations can
therefore exclude each possible degree by their sublist sums.

@perturbedmuffin suggested the modular obstruction and @Katsurado computed
factor-degree certificates. @gabrielmontufar described the loop expansion
on the companion conjecture. Credit: @vubui.
-/

namespace OMA.R_OeisA69191_conjecture_1_R3
open Matrix Polynomial OeisA69191

private lemma divisor_degrees {K : Type*} [Field K] (fs : List K[X])
    (primes : ∀ a ∈ fs, Irreducible a) (q : K[X]) (nq : q ≠ 0) (divides : q ∣ fs.prod) :
    ∃ ds : List ℕ, ds.Sublist (fs.map natDegree) ∧ ds.sum = q.natDegree := by
  induction fs generalizing q with
  | nil =>
    refine ⟨[],List.Sublist.slnil,?_⟩
    exact (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (by simpa using divides))).symm
  | cons a fs ih =>
    have ha := primes a (by simp)
    have rest : ∀ b ∈ fs, Irreducible b := fun b hb => primes b (by simp [hb])
    obtain ⟨h,hh⟩ := divides
    rw [List.prod_cons] at hh
    have haqh : a ∣ q*h := by rw [← hh]; exact dvd_mul_right _ _
    rcases ha.prime.dvd_mul.mp haqh with aq | ah
    · obtain ⟨g, rfl⟩ := aq
      have ng : g ≠ 0 := by intro nz; simp [nz] at nq
      have eqn : fs.prod = g*h := by apply mul_left_cancel₀ ha.ne_zero; simpa [mul_assoc] using hh
      obtain ⟨ds,sub,degree⟩ := ih rest g ng ⟨h,eqn⟩
      refine ⟨a.natDegree::ds, sub.cons_cons _, ?_⟩
      simp [degree,natDegree_mul ha.ne_zero ng]
    · obtain ⟨g,rfl⟩ := ah
      have eqn : fs.prod = q*g := by
        apply mul_left_cancel₀ ha.ne_zero
        calc
          _ = q*(a*g) := hh
          _ = _ := by ring
      obtain ⟨ds,sub,degree⟩ := ih rest q nq ⟨g,eqn⟩
      exact ⟨ds,sub.cons _,degree⟩

private theorem irreducible_of_certificates (f : ℤ[X]) (hf : f.Monic) (h1 : f ≠ 1)
    (cert : ∀ d ∈ Finset.Ioc 0 (f.natDegree/2), ∃ p : ℕ, ∃ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ∃ fs : List (Polynomial (ZMod p)),
        (∀ a ∈ fs, Irreducible a) ∧ fs.prod = f.map (Int.castRingHom _) ∧
        ∀ ds : List ℕ, ds.Sublist (fs.map natDegree) → ds.sum ≠ d) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  apply (hf.irreducible_iff_irreducible_map_fraction_map).mp
  apply (hf.irreducible_iff_lt_natDegree_lt h1).mpr
  intro q hq hd hdiv
  obtain ⟨p,hp,fs,hfs,eqn,excluded⟩ := cert q.natDegree hd
  let : Fact p.Prime := ⟨hp⟩
  let hom := Int.castRingHom (ZMod p)
  have divides : q.map hom ∣ fs.prod := by rw [eqn]; exact Polynomial.map_dvd hom hdiv
  obtain ⟨ds,sub,summation⟩ := divisor_degrees fs hfs (q.map hom) (hq.map hom).ne_zero divides
  apply excluded ds sub
  exact summation.trans (hq.natDegree_map hom)

def H1 : Prop :=
  ∀ k : ℕ,
    let G := fun m s : ℕ =>
      let C : Matrix (Fin ((m+1)/2)) (Fin (m/2)) ℤ :=
        fun i j => if (2*(i.val+j.val+s)+3).Prime then 1 else 0
      X^(m%2) * (C.transpose*C).charpoly.comp (X^2)
    (primeMatrix ℤ (k+1)).charpoly = G (k+1) 0 - G k 1

def H2 : Prop :=
  ∀ k : ℕ, 24 ≤ k+1 → ∀ d ∈ Finset.Ioc 0 ((k+1)/2), ∃ p : ℕ, ∃ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    let G := fun m s : ℕ =>
      let C : Matrix (Fin ((m+1)/2)) (Fin (m/2)) ℤ :=
        fun i j => if (2*(i.val+j.val+s)+3).Prime then 1 else 0
      X^(m%2) * (C.transpose*C).charpoly.comp (X^2)
    ∃ fs : List (Polynomial (ZMod p)),
      (∀ a ∈ fs, Irreducible a) ∧ fs.prod = (G (k+1) 0 - G k 1).map (Int.castRingHom _) ∧
      ∀ ds : List ℕ, ds.Sublist (fs.map natDegree) → ds.sum ≠ d

theorem main : H1 → H2 → type_of% @OeisA69191.conjecture_1 := by
  intro expand cert n hn
  cases n with
  | zero => omega
  | succ k =>
    let A := primeMatrix ℤ (k+1)
    have transport : A.map (algebraMap ℤ ℚ) = primeMatrix ℚ (k+1) := by
      ext i j
      simp only [A, Matrix.map_apply, primeMatrix]
      split <;> simp
    rw [← transport, Matrix.charpoly_map]
    apply irreducible_of_certificates A.charpoly A.charpoly_monic
    · intro h
      have deg := congrArg natDegree h
      simp at deg
    · intro d hd
      rw [expand k]
      exact cert k hn d (by simpa using hd)

end OMA.R_OeisA69191_conjecture_1_R3
