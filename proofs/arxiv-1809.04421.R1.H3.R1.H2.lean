import OMAReductions.R_arxiv_1809_04421_R1_H3_R1

namespace DecomposeFertility

theorem generate :
  ∀ F : List ℕ → ℕ → ℕ, ((F [] = fun i => if i = 0 then 1 else 0) ∧
    ∀ (L R : List ℕ) (m : ℕ), (∀ x ∈ L ++ R, x < m) →
      F (L ++ [m] ++ R) = fun j => match j with
        | 0 => 0
        | n+1 => ∑ i ∈ Finset.range (n+1),
            (F L i + 2 * F L (i+1) + F L (i+2)) * F R (n-i)) →
    ∀ P : ℕ → (ℕ → ℕ) → Prop, P 0 (fun i => if i = 0 then 1 else 0) →
      (∀ a b f g, P a f → P b g →
        P (a+b+1) (fun j => match j with
          | 0 => 0
          | n+1 => ∑ i ∈ Finset.range (n+1), (f i + 2*f (i+1) + f (i+2)) * g (n-i))) →
      ∀ w : List ℕ, w.Nodup → P w.length (F w) := by
  intro F rule P base close w nd
  suffices ∀ n : ℕ, ∀ w : List ℕ, w.length = n → w.Nodup → P w.length (F w) from
    this w.length w rfl nd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hn
    by_cases hz : v = []
    · subst v; rw [rule.1]; exact base
    have ne : v.toFinset.Nonempty := by simpa [List.toFinset_nonempty_iff] using hz
    let m := v.toFinset.max' ne
    have mem : m ∈ v := List.mem_toFinset.mp (Finset.max'_mem _ ne)
    have upper : ∀ x ∈ v, x ≤ m := fun x hx => Finset.le_max' _ _ (List.mem_toFinset.mpr hx)
    obtain ⟨L,R,e⟩ := List.append_of_mem mem
    rw [e] at hn hv upper ⊢
    obtain ⟨hl,hr,dis⟩ := List.nodup_append.mp hn
    obtain ⟨nm,hr⟩ := List.nodup_cons.mp hr
    have mx : ∀ x ∈ L ++ R, x < m := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact lt_of_le_of_ne (upper x (by simp [hx])) (dis x hx m (by simp))
      · exact lt_of_le_of_ne (upper x (by simp [hx])) (by rintro rfl; contradiction)
    simp only [List.length_append,List.length_cons] at hv
    have l := ih L.length (by omega) L rfl hl
    have r := ih R.length (by omega) R rfl hr
    have he := rule.2 L R m mx
    rw [List.append_assoc,List.singleton_append] at he
    rw [he, List.length_append,List.length_cons,show L.length + (R.length+1) =
      L.length + R.length + 1 by omega]
    exact close _ _ _ _ l r
end DecomposeFertility

theorem OMA.solution : OMA.R_arxiv_1809_04421_R1_H3_R1.H2 := DecomposeFertility.generate
