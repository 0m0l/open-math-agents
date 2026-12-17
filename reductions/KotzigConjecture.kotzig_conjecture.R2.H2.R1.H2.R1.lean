import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1

/-
Order the spider's legs from longest to shortest. Assign the first edges
the smallest block of differences, the second edges the next block, and
the third edges the last block. Sum the differences along each leg. The
three resulting vertex layers lie in separate intervals below 2n + 1.
Reversing edges supplies the remaining differences modulo 2n + 1.
For related graceful labelings of equal-leg spiders, see Bahls, Lake and Wertheim (2010),
https://msp.org/involve/2010/3-3/involve-v3-n3-p01-p.pdf.
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1

private abbrev Spider (a b c : ℕ) := Unit ⊕ (Fin (a + b + c) ⊕ (Fin (b + c) ⊕ Fin c))

private def spiderLabel {a b c : ℕ} : Spider a b c → ℕ
  | .inl _ => 0
  | .inr (.inl i) => i.val + 1
  | .inr (.inr (.inl j)) => a + b + c + 2 * (j.val + 1)
  | .inr (.inr (.inr k)) => 2 * (a + b + c) + (b + c) + 3 * (k.val + 1)

private theorem label_lt {a b c : ℕ} (x : Spider a b c) :
    spiderLabel x < 2 * (a + 2 * b + 3 * c) + 1 := by
  rcases x with (⟨⟩ | (i | (j | k)))
  · change 0 < 2 * (a + 2 * b + 3 * c) + 1
    omega
  · have hi := i.isLt
    simp only [spiderLabel]
    omega
  · have hj := j.isLt
    simp only [spiderLabel]
    omega
  · have hk := k.isLt
    simp only [spiderLabel]
    omega

private theorem label_injective {a b c : ℕ} : Function.Injective (@spiderLabel a b c) := by
  rintro (⟨⟩ | (i | (j | k))) (⟨⟩ | (i' | (j' | k'))) h
  · rfl
  · change 0 = i'.val + 1 at h
    omega
  · change 0 = a + b + c + 2 * (j'.val + 1) at h
    omega
  · change 0 = 2 * (a + b + c) + (b + c) + 3 * (k'.val + 1) at h
    omega
  · change i.val + 1 = 0 at h
    omega
  · change i.val + 1 = i'.val + 1 at h
    exact congrArg (fun t : Fin (a + b + c) => (Sum.inr (Sum.inl t) : Spider a b c))
      (Fin.ext (by omega))
  · change i.val + 1 = a + b + c + 2 * (j'.val + 1) at h
    have hi := i.isLt
    omega
  · change i.val + 1 = 2 * (a + b + c) + (b + c) + 3 * (k'.val + 1) at h
    have hi := i.isLt
    omega
  · change a + b + c + 2 * (j.val + 1) = 0 at h
    omega
  · change a + b + c + 2 * (j.val + 1) = i'.val + 1 at h
    have hi := i'.isLt
    omega
  · change a + b + c + 2 * (j.val + 1) = a + b + c + 2 * (j'.val + 1) at h
    exact congrArg (fun t : Fin (b + c) => (Sum.inr (Sum.inr (Sum.inl t)) : Spider a b c))
      (Fin.ext (by omega))
  · change a + b + c + 2 * (j.val + 1) = 2 * (a + b + c) + (b + c) + 3 * (k'.val + 1) at h
    have hj := j.isLt
    omega
  · change 2 * (a + b + c) + (b + c) + 3 * (k.val + 1) = 0 at h
    omega
  · change 2 * (a + b + c) + (b + c) + 3 * (k.val + 1) = i'.val + 1 at h
    have hi := i'.isLt
    omega
  · change 2 * (a + b + c) + (b + c) + 3 * (k.val + 1) = a + b + c + 2 * (j'.val + 1) at h
    have hj := j'.isLt
    omega
  · change 2 * (a + b + c) + (b + c) + 3 * (k.val + 1) =
      2 * (a + b + c) + (b + c) + 3 * (k'.val + 1) at h
    exact congrArg (fun t : Fin c => (Sum.inr (Sum.inr (Sum.inr t)) : Spider a b c))
      (Fin.ext (by omega))

private theorem positive_differences {V : Type} {n : ℕ} (T : SimpleGraph V)
    (g : V ↪ Fin (2 * n + 1))
    (h : ∀ t : ℕ, 1 ≤ t → t ≤ n → ∃ x y, T.Adj x y ∧ (g y).val - (g x).val = t) :
    ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ x y, T.Adj x y ∧ g y - g x = d := by
  intro d hd
  have hdVal : d.val ≠ 0 := fun hh => hd (Fin.ext (by simpa using hh))
  have hdBound := d.isLt
  by_cases hdSmall : d.val ≤ n
  · obtain ⟨x, y, hxy, heq⟩ := h d.val (by omega) hdSmall
    have hle : g x ≤ g y := by
      change (g x).val ≤ (g y).val
      omega
    exact ⟨x, y, hxy, Fin.ext ((Fin.sub_val_of_le hle).trans heq)⟩
  · let t := 2 * n + 1 - d.val
    have htPos : 1 ≤ t := by
      dsimp [t]
      omega
    have htBound : t ≤ n := by
      dsimp [t]
      omega
    obtain ⟨x, y, hxy, heq⟩ := h t htPos htBound
    have hlt : g x < g y := by
      change (g x).val < (g y).val
      omega
    have hwrap := (Fin.coe_sub_iff_lt (a := g x) (b := g y)).mpr hlt
    change (g x - g y).val = 2 * n + 1 + (g x).val - (g y).val at hwrap
    refine ⟨y, x, hxy.symm, Fin.ext ?_⟩
    dsimp [t] at heq
    omega

private theorem label_spider {V : Type} (T : SimpleGraph V) (a b c : ℕ) (f : Spider a b c ≃ V)
    (h₁ : ∀ i : Fin (a + b + c), T.Adj (f (.inl ())) (f (.inr (.inl i))))
    (h₂ : ∀ j : Fin (b + c),
      T.Adj (f (.inr (.inl (j.castLE (by omega : b + c ≤ a + b + c)))))
        (f (.inr (.inr (.inl j)))))
    (h₃ : ∀ k : Fin c,
      T.Adj (f (.inr (.inr (.inl (k.castLE (by omega : c ≤ b + c))))))
        (f (.inr (.inr (.inr k))))) :
    ∃ g : V ↪ Fin (2 * (a + 2 * b + 3 * c) + 1),
      ∀ d : Fin (2 * (a + 2 * b + 3 * c) + 1), d ≠ 0 → ∃ x y, T.Adj x y ∧ g y - g x = d := by
  let g : V ↪ Fin (2 * (a + 2 * b + 3 * c) + 1) :=
    ⟨fun v => ⟨spiderLabel (f.symm v), label_lt _⟩,
      fun x y h => f.symm.injective (label_injective (congrArg Fin.val h))⟩
  have at_vertex (x : Spider a b c) : (g (f x)).val = spiderLabel x := by
    change spiderLabel (f.symm (f x)) = spiderLabel x
    rw [f.symm_apply_apply]
  refine ⟨g, positive_differences T g ?_⟩
  intro t ht hn
  by_cases hFirst : t ≤ a + b + c
  · let i : Fin (a + b + c) := ⟨t - 1, by omega⟩
    refine ⟨_, _, h₁ i, ?_⟩
    simp only [at_vertex, spiderLabel]
    change t - 1 + 1 - 0 = t
    omega
  · by_cases hSecond : t ≤ (a + b + c) + (b + c)
    · let j : Fin (b + c) := ⟨t - (a + b + c) - 1, by omega⟩
      refine ⟨_, _, h₂ j, ?_⟩
      simp only [at_vertex, spiderLabel]
      change a + b + c + 2 * (j.val + 1) - (j.val + 1) = t
      dsimp [j]
      omega
    · let k : Fin c := ⟨t - (a + b + c) - (b + c) - 1, by omega⟩
      refine ⟨_, _, h₃ k, ?_⟩
      simp only [at_vertex, spiderLabel]
      change 2 * (a + b + c) + (b + c) + 3 * (k.val + 1) -
        (a + b + c + 2 * (k.val + 1)) = t
      dsimp [k]
      omega

/-- Radius-three trees remaining after the short spiders have been labeled. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ (W : Set V) (k : ℕ), k ≤ n ∧ (T.induce W).IsTree ∧
        (T.induce W).edgeSet.ncard = k ∧
        (∃ edge : Fin k ≃ (T.induce W).edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
          ∃ u : W, u ∈ (edge i).val ∧ u ∈ (edge j).val) ∧
        Nonempty (Fin (n - k) ≃ {v // v ∉ W}) ∧
        (∀ v ∉ W, ∃ u : W, T.Adj u.val v)) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
      (¬ ∃ (a b c : ℕ) (f : Unit ⊕ (Fin (a + b + c) ⊕ (Fin (b + c) ⊕ Fin c)) ≃ V),
        n = a + 2 * b + 3 * c ∧
        (∀ i : Fin (a + b + c), T.Adj (f (.inl ())) (f (.inr (.inl i)))) ∧
        (∀ j : Fin (b + c),
          T.Adj (f (.inr (.inl (j.castLE (by omega : b + c ≤ a + b + c)))))
            (f (.inr (.inr (.inl j))))) ∧
        (∀ k : Fin c,
          T.Adj (f (.inr (.inr (.inl (k.castLE (by omega : c ≤ b + c))))))
            (f (.inr (.inr (.inr k)))))) →
      (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
      ∃ g : V ↪ Fin (2 * n + 1),
        ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d

/-- Larger-radius trees remaining after the short spiders have been labeled. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ (W : Set V) (k : ℕ), k ≤ n ∧ (T.induce W).IsTree ∧
        (T.induce W).edgeSet.ncard = k ∧
        (∃ edge : Fin k ≃ (T.induce W).edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
          ∃ u : W, u ∈ (edge i).val ∧ u ∈ (edge j).val) ∧
        Nonempty (Fin (n - k) ≃ {v // v ∉ W}) ∧
        (∀ v ∉ W, ∃ u : W, T.Adj u.val v)) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
      (¬ ∃ (a b c : ℕ) (f : Unit ⊕ (Fin (a + b + c) ⊕ (Fin (b + c) ⊕ Fin c)) ≃ V),
        n = a + 2 * b + 3 * c ∧
        (∀ i : Fin (a + b + c), T.Adj (f (.inl ())) (f (.inr (.inl i)))) ∧
        (∀ j : Fin (b + c),
          T.Adj (f (.inr (.inl (j.castLE (by omega : b + c ≤ a + b + c)))))
            (f (.inr (.inr (.inl j))))) ∧
        (∀ k : Fin c,
          T.Adj (f (.inr (.inr (.inl (k.castLE (by omega : c ≤ b + c))))))
            (f (.inr (.inr (.inr k)))))) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
      ∃ g : V ↪ Fin (2 * n + 1),
        ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d

theorem main : H1 → H2 → OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1.H2 := by
  classical
  intro hNear hFar V _ T hTree n hn hNoCore hRadius2
  by_cases hs : ∃ (a b c : ℕ) (f : Spider a b c ≃ V), n = a + 2 * b + 3 * c ∧
      (∀ i : Fin (a + b + c), T.Adj (f (.inl ())) (f (.inr (.inl i)))) ∧
      (∀ j : Fin (b + c),
        T.Adj (f (.inr (.inl (j.castLE (by omega : b + c ≤ a + b + c)))))
          (f (.inr (.inr (.inl j))))) ∧
      (∀ k : Fin c,
        T.Adj (f (.inr (.inr (.inl (k.castLE (by omega : c ≤ b + c))))))
          (f (.inr (.inr (.inr k)))))
  · obtain ⟨a, b, c, f, hSize, h₁, h₂, h₃⟩ := hs
    rw [hSize]
    exact label_spider T a b c f h₁ h₂ h₃
  · by_cases hr : ∃ c : V, ∀ v : V, T.dist c v ≤ 3
    · exact hNear T hTree n hn hNoCore hRadius2 hs hr
    · exact hFar T hTree n hn hNoCore hRadius2 hs hr

end OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1
