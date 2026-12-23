import OMAStatements.S_mo_135393

open OMA.S_mo_135393

namespace OMA.P_mo_135393

open Set

def cube : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ : ℕ => Icc (0 : ℝ) 1)

lemma cube_convex : Convex ℝ cube := by
  exact convex_pi (fun _ _ => convex_Icc 0 1)

lemma update_mem {x : ℕ → ℝ} (hx : x ∈ cube) (k : ℕ) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : Function.update x k c ∈ cube := by
  intro l hl
  by_cases he : l = k
  · subst l
    simpa using hc
  · simpa [Function.update_of_ne he] using hx l hl

lemma choose_coord (a : ℝ) : ∃ c ∈ Icc (0 : ℝ) 1, c ≠ a := by
  by_cases h : a = 0
  · exact ⟨1, by norm_num, by simp [h]⟩
  · exact ⟨0, by norm_num, Ne.symm h⟩

lemma join_safe {S : Set (ℕ → ℝ)} {k : ℕ} {a : ℝ}
    (ha : ∀ w ∈ S, w k = a) {x y : ℕ → ℝ}
    (hx : x ∈ cube \ S) (hy : y ∈ cube)
    (hne : y k ≠ a) (hcases : x k = y k ∨ x k = a) :
    JoinedIn (cube \ S) x y := by
  apply JoinedIn.of_segment_subset
  intro w hw
  refine ⟨cube_convex.segment_subset hx.1 hy hw, ?_⟩
  intro hs
  have he := ha w hs
  rw [segment_eq_image' ℝ] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  change x k + t * (y k - x k) = a at he
  rcases hcases with h | h
  · rw [h, sub_self, mul_zero, add_zero] at he
    exact hne he
  · by_cases ht0 : t = 0
    · apply hx.2
      simpa [ht0] using hs
    · rw [h] at he
      have hm : t * (y k - a) = 0 := by linarith
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ht0))

end OMA.P_mo_135393

open OMA.P_mo_135393

theorem OMA.solution : type_of% @OMA.S_mo_135393.main := by
  intro S i j hij
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  change IsPathConnected (cube \ S)
  obtain ⟨c, hc, hca⟩ := choose_coord a
  obtain ⟨d, hd, hdb⟩ := choose_coord b
  let p : ℕ → ℝ := Function.update (fun _ : ℕ => d) i c
  have hpi : p i = c := by simp [p]
  have hpj : p j = d := by simp [p, Ne.symm hij]
  have hp : p ∈ cube := update_mem (fun _ _ => hd) i hc
  have hps : p ∈ cube \ S := ⟨hp, fun hs => hca (hpi.symm.trans (ha p hs))⟩
  refine ⟨p, hps, ?_⟩
  intro x hx
  apply JoinedIn.symm
  by_cases hxi : x i = a
  · exact join_safe ha hx hp (hpi ▸ hca) (Or.inr hxi)
  · let z := Function.update x j d
    have hzi : z i = x i := by simp [z, hij]
    have hzj : z j = d := by simp [z]
    have hz : z ∈ cube := update_mem hx.1 j hd
    have hzs : z ∈ cube \ S := ⟨hz, fun hs => hdb (hzj.symm.trans (hb z hs))⟩
    have h₁ : JoinedIn (cube \ S) x z :=
      join_safe ha hx hz (hzi ▸ hxi) (Or.inl hzi.symm)
    have h₂ : JoinedIn (cube \ S) z p :=
      join_safe hb hzs hp (hpj ▸ hdb) (Or.inl (hzj.trans hpj.symm))
    exact h₁.trans h₂
