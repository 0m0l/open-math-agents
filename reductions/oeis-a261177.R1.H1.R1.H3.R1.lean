import OMAReductions.R_oeis_a261177_R1_H1_R1

/-!
Delacorte upper bounds for sides five through eight. Work with the
position of each label, indexed from zero. The d-th term uses only
multiples of d. The high divisors with just one multiple disappear.
H1 connects this sparse objective to the ordered pair sum, including
the division in ℕ. H2 is the finite packing bound.
Centered moments follow @thehalvo's formulation on the desk.
-/
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1
open OMA.S_oeis_a261177 Finset

def H1 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n × Fin n)),
    let g : Fin (n*n) → Fin n × Fin n := fun i => σ.symm (finProdFinEquiv.symm i)
    let x := fun i => 2 * ((g i).1.val : ℤ) - (n-1 : ℤ)
    let y := fun i => 2 * ((g i).2.val : ℤ) - (n-1 : ℤ)
    4 * (val n (fun p => (finProdFinEquiv (σ p)).val + 1) : ℤ) =
      ∑ d ∈ Icc 1 (n*n/2),
        let s := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, (x i ^ 2 + y i ^ 2)) -
          (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 8 →
    ∀ g : Fin (n*n) → Fin n × Fin n, Function.Injective g →
    let x := fun i => 2 * ((g i).1.val : ℤ) - (n-1 : ℤ)
    let y := fun i => 2 * ((g i).2.val : ℤ) - (n-1 : ℤ)
    (∑ d ∈ Icc 1 (n*n/2),
        let s := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, (x i ^ 2 + y i ^ 2)) -
          (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)) ≤
      4 * ((([0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378,
        1101739, 1936342, 3216080] : List ℕ).getD n 0) : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1.H3 := by
  intro normalize pack n hn hn' σ
  have h := pack n hn hn' (fun i => σ.symm (finProdFinEquiv.symm i))
    (σ.symm.injective.comp finProdFinEquiv.symm.injective)
  have he := normalize n σ
  dsimp only at h he
  rw [← he] at h
  omega

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1
