import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R3

/-!
Erdos325.erdos_325.variants.wooley.R3.H3: the sixth moment of an exponential sum over `AddCircle 1`
counts pairs of triples with equal sums (Parseval).

Own proof (proverW62): expand `F t ^ 3` as a sum over triples with `fourier_add`, write
`‖F t‖ ^ 6 = F t ^ 3 * conj (F t ^ 3)`, integrate each `fourier k` (integral `1` at `k = 0` and `0`
otherwise, by Mathlib's `fourier_add_half_inv_index` as in `orthonormal_fourier`), and regroup the
pairs by the common value of the sum.
-/

open Finset AddCircle MeasureTheory ComplexConjugate

namespace OMA.Erdos325WooleyR3H3

lemma fint (k : ℤ) : Integrable (fun t : AddCircle (1 : ℝ) => fourier k t) haarAddCircle := by
  have h := (integrable_const (1 : ℂ) :
    Integrable (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) haarAddCircle).fourier_smul k
  simpa using h

lemma fint_eq (k : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier k t ∂haarAddCircle = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
      (fourier_add_half_inv_index h (by norm_num : (0 : ℝ) < 1))

lemma count {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    (∑ n ∈ S.image f, ((S.filter (fun u => f u = n)).card : ℝ) ^ 2) =
      ∑ u ∈ S, ∑ v ∈ S, (if f u = f v then (1 : ℝ) else 0) := by
  calc (∑ n ∈ S.image f, ((S.filter (fun u => f u = n)).card : ℝ) ^ 2)
      = ∑ n ∈ S.image f, ∑ u ∈ S.filter (fun u => f u = n),
          ((S.filter (fun v => f u = f v)).card : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sq]
        have : ∀ u ∈ S.filter (fun u => f u = n),
            ((S.filter (fun v => f u = f v)).card : ℝ) =
              ((S.filter (fun v => f v = n)).card : ℝ) := by
          intro u hu
          have hun : f u = n := (Finset.mem_filter.mp hu).2
          congr 2
          ext v
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hv, e⟩; exact ⟨hv, e ▸ hun⟩
          · rintro ⟨hv, e⟩; exact ⟨hv, hun.trans e.symm⟩
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ u ∈ S, ((S.filter (fun v => f u = f v)).card : ℝ) :=
        Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem f hu) _
    _ = ∑ u ∈ S, ∑ v ∈ S, (if f u = f v then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_boole]

end OMA.Erdos325WooleyR3H3

open OMA.Erdos325WooleyR3H3 in
theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_wooley_R3.H3 := by
  intro A g S f
  have hcube : ∀ t : AddCircle (1 : ℝ),
      (∑ a ∈ A, fourier (g a : ℤ) t) ^ 3 = ∑ u ∈ S, fourier (f u : ℤ) t := by
    intro t
    simp only [S, f, Finset.sum_product, pow_succ, pow_zero, one_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    push_cast
    rw [fourier_add, fourier_add]
    ring
  have hpt : ∀ t : AddCircle (1 : ℝ), ((‖∑ a ∈ A, fourier (g a : ℤ) t‖ ^ 6 : ℝ) : ℂ) =
      ∑ u ∈ S, ∑ v ∈ S, fourier ((f u : ℤ) - (f v : ℤ)) t := by
    intro t
    have h6 : ‖∑ a ∈ A, fourier (g a : ℤ) t‖ ^ 6 = ‖(∑ a ∈ A, fourier (g a : ℤ) t) ^ 3‖ ^ 2 := by
      rw [norm_pow, ← pow_mul]
    rw [h6, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hcube t, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]
  have hint : ((∫ t : AddCircle (1 : ℝ), ‖∑ a ∈ A, fourier (g a : ℤ) t‖ ^ 6 ∂haarAddCircle : ℝ) : ℂ) =
      ∑ u ∈ S, ∑ v ∈ S, (if f u = f v then (1 : ℂ) else 0) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => fint _))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ (fun v _ => fint _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [fint_eq]
    simp only [sub_eq_zero, Nat.cast_inj]
  rw [count S f]
  apply Complex.ofReal_injective
  rw [hint]
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp
