import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (311, 1, false)] 313 4 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (313, 1, false)] 315 4 (10 ^ 21)

def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (317, 1, false)] 319 4 (10 ^ 21)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hbox1 hbox2 hbox3 xs ys hu hm hp n hlt hw hproper
  cases ys with
  | nil => have hlen := hm.2.2; simp at hlen
  | cons y ys =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hs, ht, hlen⟩ := hm
    obtain ⟨hlo, _, hprime, hodd, he, htail⟩ := ht
    have hlo' : 309 ≤ p := hlo
    have hhi : p < 331 := hu.resolve_left (by decide) (p, e) (by simp)
    have hidx : p - 309 < 22 := by omega
    have hvalue : 309 + (p - 309) = p := by omega
    have hpossible : ∀ i : Fin 22, (309 + i.val).Prime →
        Odd (309 + i.val) → 309 + i.val ∈ ([311, 313, 317] : List ℕ) := by decide +kernel
    have hmem : p ∈ ([311, 313, 317] : List ℕ) := by
      simpa only [hvalue] using hpossible ⟨p - 309, hidx⟩
        (hvalue.symm ▸ hprime) (hvalue.symm ▸ hodd)
    have happ : xs ++ ((p, e) :: ys) = (xs ++ [(p, e)]) ++ ys := by simp
    dsimp only [n] at hlt hw hproper
    rw [happ] at hp hlt hw hproper
    have hlength : ys.length = 4 := by simpa using hlen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hbox1 (xs ++ [(311, e)]) ys
        ⟨List.rel_append hs (.cons ⟨hprime, rfl, he, by simp⟩ .nil), htail, hlength⟩
        hp hlt hw hproper
    · exact hbox2 (xs ++ [(313, e)]) ys
        ⟨List.rel_append hs (.cons ⟨hprime, rfl, he, by simp⟩ .nil), htail, hlength⟩
        hp hlt hw hproper
    · exact hbox3 (xs ++ [(317, e)]) ys
        ⟨List.rel_append hs (.cons ⟨hprime, rfl, he, by simp⟩ .nil), htail, hlength⟩
        hp hlt hw hproper

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
