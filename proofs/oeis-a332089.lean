import OMAStatements.S_oeis_a332089

open OMA.S_oeis_a332089

namespace OMA.P_oeis_a332089

/-! ## Part 1: Robin Houston's length-872 superpermutation of order 6 (shifted to `0..5`) -/

private def houstonNat : List ℕ := [
  0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 5, 1, 2, 3, 4, 0, 1, 5, 2, 3, 4, 0, 1, 2, 5, 3, 4, 0,
  2, 1, 5, 3, 4, 0, 2, 5, 1, 3, 4, 0, 2, 5, 3, 1, 4, 0, 2, 5, 3, 4, 1, 0, 2, 5, 3, 4, 0, 1,
  2, 3, 5, 4, 0, 1, 2, 3, 0, 4, 5, 1, 2, 3, 0, 4, 1, 5, 2, 3, 0, 4, 1, 2, 5, 3, 0, 4, 1, 2,
  3, 5, 0, 4, 1, 2, 3, 0, 5, 4, 1, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 4, 2, 5, 3, 0, 1, 4, 2, 3,
  5, 0, 1, 4, 2, 3, 0, 5, 1, 4, 2, 3, 0, 1, 5, 4, 2, 3, 0, 1, 2, 4, 5, 3, 0, 1, 2, 4, 3, 5,
  0, 1, 2, 4, 3, 0, 5, 1, 2, 4, 3, 0, 1, 5, 2, 4, 3, 0, 1, 2, 5, 4, 3, 0, 2, 1, 5, 4, 3, 2,
  0, 1, 5, 3, 4, 2, 0, 5, 1, 3, 2, 4, 0, 5, 1, 3, 2, 0, 4, 5, 1, 3, 2, 0, 5, 4, 1, 3, 2, 0,
  5, 1, 4, 3, 2, 0, 5, 1, 3, 4, 2, 0, 5, 3, 1, 4, 2, 0, 3, 5, 1, 4, 2, 0, 3, 1, 5, 4, 2, 0,
  3, 1, 4, 5, 2, 0, 3, 1, 4, 2, 5, 0, 3, 1, 4, 2, 0, 5, 3, 4, 1, 2, 0, 3, 5, 4, 1, 2, 0, 3,
  4, 5, 1, 2, 0, 3, 4, 1, 5, 2, 0, 3, 4, 1, 2, 5, 0, 3, 4, 1, 2, 0, 5, 3, 4, 2, 1, 0, 5, 3,
  4, 2, 0, 1, 5, 3, 2, 4, 0, 1, 5, 3, 2, 0, 4, 1, 5, 3, 2, 0, 1, 4, 5, 3, 2, 1, 0, 4, 5, 3,
  1, 2, 0, 4, 3, 5, 1, 2, 0, 4, 3, 1, 5, 2, 0, 4, 3, 1, 2, 5, 0, 4, 3, 1, 2, 0, 5, 4, 3, 1,
  2, 0, 4, 5, 3, 1, 0, 2, 4, 5, 3, 1, 0, 4, 2, 5, 1, 3, 0, 4, 2, 5, 1, 0, 3, 4, 2, 5, 1, 0,
  4, 3, 2, 5, 1, 0, 4, 2, 3, 5, 1, 0, 2, 4, 3, 5, 1, 0, 2, 3, 4, 5, 1, 0, 2, 3, 5, 4, 1, 0,
  2, 3, 5, 1, 4, 0, 2, 3, 5, 1, 0, 4, 2, 5, 3, 1, 0, 4, 5, 2, 3, 1, 0, 5, 4, 2, 3, 1, 0, 5,
  2, 4, 3, 1, 0, 5, 2, 3, 4, 1, 0, 5, 2, 3, 1, 4, 0, 5, 2, 3, 1, 0, 4, 5, 3, 2, 1, 4, 0, 5,
  3, 2, 1, 4, 5, 0, 3, 2, 1, 4, 5, 3, 0, 2, 1, 4, 5, 3, 2, 0, 1, 5, 4, 3, 2, 1, 0, 5, 4, 3,
  2, 1, 5, 0, 4, 2, 3, 1, 5, 0, 2, 4, 3, 1, 5, 0, 2, 3, 4, 1, 5, 0, 2, 3, 1, 4, 5, 0, 2, 3,
  1, 5, 4, 0, 2, 3, 1, 5, 0, 4, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4, 2, 0, 1, 3, 5, 2, 4, 0, 1,
  3, 5, 2, 0, 4, 1, 3, 5, 2, 0, 1, 4, 3, 5, 2, 1, 0, 4, 3, 5, 2, 1, 4, 0, 3, 5, 2, 1, 4, 3,
  0, 5, 2, 1, 4, 3, 5, 0, 2, 1, 4, 3, 5, 2, 0, 1, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 3, 0, 4,
  5, 2, 1, 3, 4, 0, 5, 2, 1, 3, 4, 5, 0, 2, 1, 3, 4, 5, 2, 0, 1, 3, 5, 4, 2, 1, 0, 3, 5, 4,
  2, 1, 3, 0, 5, 4, 2, 1, 3, 5, 0, 4, 2, 1, 5, 3, 0, 4, 2, 1, 5, 0, 3, 4, 2, 1, 5, 0, 4, 3,
  2, 1, 5, 4, 0, 3, 2, 5, 1, 4, 0, 3, 2, 5, 4, 1, 0, 3, 2, 4, 5, 1, 0, 3, 2, 4, 1, 5, 0, 3,
  2, 4, 1, 0, 5, 3, 2, 4, 1, 0, 3, 5, 2, 4, 1, 0, 3, 2, 5, 4, 0, 1, 3, 2, 5, 0, 4, 1, 3, 2,
  5, 0, 1, 4, 3, 2, 5, 0, 1, 3, 4, 2, 5, 0, 1, 3, 2, 4, 5, 0, 1, 3, 2, 5, 4, 0, 3, 1, 2, 4,
  5, 0, 3, 1, 2, 4, 0, 5, 3, 1, 2, 4, 0, 3, 5, 1, 2, 4, 0, 3, 1, 5, 2, 4, 0, 3, 1, 2, 5, 4,
  0, 3, 2, 1, 5, 4, 3, 0, 2, 5, 1, 4, 3, 0, 2, 5, 4, 1, 3, 0, 2, 4, 5, 1, 3, 0, 2, 4, 1, 5,
  3, 0, 2, 4, 1, 3, 5, 0, 2, 4, 1, 3, 0, 5, 2, 4, 1, 3, 0, 2, 5, 4, 3, 1, 0, 2, 5, 4, 3, 0,
  1, 2
]

/-! ## Part 2: Linear window scanner and structural merge sort for permutation codes -/

private def lt6 (a : ℕ) : Bool := Nat.ble (a + 1) 6

private def ne6 (a b : ℕ) : Bool := !Nat.beq a b

private def isPerm6Nat (a b c d e f : ℕ) : Bool :=
  lt6 a && lt6 b && lt6 c && lt6 d && lt6 e && lt6 f &&
  ne6 a b && ne6 a c && ne6 a d && ne6 a e && ne6 a f &&
  ne6 b c && ne6 b d && ne6 b e && ne6 b f &&
  ne6 c d && ne6 c e && ne6 c f &&
  ne6 d e && ne6 d f &&
  ne6 e f

private def code6 (a b c d e f : ℕ) : ℕ :=
  a * 7776 + b * 1296 + c * 216 + d * 36 + e * 6 + f

private def permCodes : List ℕ → List ℕ
  | a :: b :: c :: d :: e :: f :: rest =>
    let tail := permCodes (b :: c :: d :: e :: f :: rest)
    if isPerm6Nat a b c d e f then code6 a b c d e f :: tail else tail
  | _ => []

private def mergeNat : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if Nat.ble x y then x :: mergeNat k xs (y :: ys)
    else y :: mergeNat k (x :: xs) ys

private def mergePairs : List (List ℕ) → List (List ℕ)
  | a :: b :: rest => mergeNat (a.length + b.length) a b :: mergePairs rest
  | xs => xs

private def mergeAll : ℕ → List (List ℕ) → List ℕ
  | 0, x :: _ => x
  | 0, [] => []
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | k + 1, xs => mergeAll k (mergePairs xs)

private def sortNat (l : List ℕ) : List ℕ :=
  mergeAll 10 (l.map fun x => [x])

private def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a + 1) b && isStrictlyInc (b :: rest)

/-! ## Part 3: Soundness lemmas -/

private lemma lt_six_of_lt6 {a : ℕ} (h : lt6 a = true) : a < 6 :=
  Nat.le_of_ble_eq_true h

private lemma ne_of_ne6 {a b : ℕ} (h : ne6 a b = true) : a ≠ b := by
  intro heq
  subst heq
  simp [ne6] at h

private lemma mem_permCodes :
    ∀ (l : List ℕ) (x : ℕ), x ∈ permCodes l →
      ∃ a b c d e f : ℕ,
        isPerm6Nat a b c d e f = true ∧
        code6 a b c d e f = x ∧
        [a, b, c, d, e, f] <:+: l
  | a :: b :: c :: d :: e :: f :: rest, x, hx => by
    unfold permCodes at hx
    split_ifs at hx with hperm
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨a, b, c, d, e, f, hperm, rfl, [], rest, by simp⟩
      · obtain ⟨a', b', c', d', e', f', hp, hc, s, t, hst⟩ :=
          mem_permCodes (b :: c :: d :: e :: f :: rest) x hx
        exact ⟨a', b', c', d', e', f', hp, hc, a :: s, t, by simp [hst]⟩
    · obtain ⟨a', b', c', d', e', f', hp, hc, s, t, hst⟩ :=
        mem_permCodes (b :: c :: d :: e :: f :: rest) x hx
      exact ⟨a', b', c', d', e', f', hp, hc, a :: s, t, by simp [hst]⟩
  | [], _, hx => by simp [permCodes] at hx
  | [_], _, hx => by simp [permCodes] at hx
  | [_, _], _, hx => by simp [permCodes] at hx
  | [_, _, _], _, hx => by simp [permCodes] at hx
  | [_, _, _, _], _, hx => by simp [permCodes] at hx
  | [_, _, _, _, _], _, hx => by simp [permCodes] at hx

private lemma mem_mergeNat :
    ∀ (k : ℕ) (xs ys : List ℕ) (z : ℕ), z ∈ mergeNat k xs ys → z ∈ xs ∨ z ∈ ys
  | 0, xs, ys, z, hz => by
    simp only [mergeNat, List.mem_append] at hz
    exact hz
  | _ + 1, [], ys, _, hz => Or.inr hz
  | _ + 1, _ :: _, [], _, hz => Or.inl hz
  | k + 1, x :: xs, y :: ys, z, hz => by
    unfold mergeNat at hz
    split_ifs at hz with hle
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl (by simp)
      · rcases mem_mergeNat k xs (y :: ys) z hz with hxs | hys
        · exact Or.inl (List.mem_cons_of_mem x hxs)
        · exact Or.inr hys
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr (by simp)
      · rcases mem_mergeNat k (x :: xs) ys z hz with hxs | hys
        · exact Or.inl hxs
        · exact Or.inr (List.mem_cons_of_mem y hys)

private lemma mem_mergePairs :
    ∀ (xss : List (List ℕ)) (xs : List ℕ) (z : ℕ),
      xs ∈ mergePairs xss → z ∈ xs → ∃ ys ∈ xss, z ∈ ys
  | a :: b :: rest, xs, z, hxs, hz => by
    simp only [mergePairs, List.mem_cons] at hxs
    rcases hxs with rfl | hxs
    · rcases mem_mergeNat (a.length + b.length) a b z hz with ha | hb
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩
    · obtain ⟨ys, hys, hzy⟩ := mem_mergePairs rest xs z hxs hz
      exact ⟨ys, by simp [hys], hzy⟩
  | [], xs, _, hxs, _ => by simp [mergePairs] at hxs
  | [a], xs, z, hxs, hz => by
    simp only [mergePairs, List.mem_singleton] at hxs
    exact ⟨a, by simp, hxs ▸ hz⟩

private lemma mem_mergeAll :
    ∀ (k : ℕ) (xss : List (List ℕ)) (z : ℕ),
      z ∈ mergeAll k xss → ∃ xs ∈ xss, z ∈ xs
  | 0, [], _, hz => by simp [mergeAll] at hz
  | 0, x :: rest, z, hz => ⟨x, by simp, hz⟩
  | _ + 1, [], _, hz => by simp [mergeAll] at hz
  | _ + 1, [x], z, hz => ⟨x, by simp, hz⟩
  | k + 1, x :: y :: rest, z, hz => by
    obtain ⟨xs, hxs, hzx⟩ := mem_mergeAll k (mergePairs (x :: y :: rest)) z hz
    exact mem_mergePairs (x :: y :: rest) xs z hxs hzx

private lemma mem_sortNat (l : List ℕ) (z : ℕ) (hz : z ∈ sortNat l) : z ∈ l := by
  obtain ⟨xs, hxs, hzx⟩ := mem_mergeAll 10 (l.map fun x => [x]) z hz
  simp only [List.mem_map] at hxs
  obtain ⟨y, hy, rfl⟩ := hxs
  simp only [List.mem_singleton] at hzx
  rwa [hzx]

private lemma pairwise_lt_of_isStrictlyInc :
    ∀ (l : List ℕ), isStrictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    unfold isStrictlyInc at h
    simp only [Bool.and_eq_true] at h
    have hab : a < b := Nat.le_of_ble_eq_true h.1
    have htail : (b :: rest).Pairwise (· < ·) := pairwise_lt_of_isStrictlyInc (b :: rest) h.2
    rw [List.pairwise_cons]
    refine ⟨?_, htail⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hab
    · exact lt_trans hab ((List.pairwise_cons.mp htail).1 c hc)

private lemma nodup_of_isStrictlyInc (l : List ℕ) (h : isStrictlyInc l = true) : l.Nodup :=
  (pairwise_lt_of_isStrictlyInc l h).imp fun hlt => Nat.ne_of_lt hlt

/-! ## Part 4: Encoding permutations of `Fin 6` -/

private def encodePerm (σ : Equiv.Perm (Fin 6)) : ℕ :=
  code6 (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val (σ 5).val

private lemma encodePerm_injective : Function.Injective encodePerm := by
  intro σ₁ σ₂ heq
  unfold encodePerm code6 at heq
  have h0₁ := (σ₁ 0).isLt; have h1₁ := (σ₁ 1).isLt; have h2₁ := (σ₁ 2).isLt
  have h3₁ := (σ₁ 3).isLt; have h4₁ := (σ₁ 4).isLt; have h5₁ := (σ₁ 5).isLt
  have h0₂ := (σ₂ 0).isLt; have h1₂ := (σ₂ 1).isLt; have h2₂ := (σ₂ 2).isLt
  have h3₂ := (σ₂ 3).isLt; have h4₂ := (σ₂ 4).isLt; have h5₂ := (σ₂ 5).isLt
  have h0 : (σ₁ 0).val = (σ₂ 0).val := by omega
  have h1 : (σ₁ 1).val = (σ₂ 1).val := by omega
  have h2 : (σ₁ 2).val = (σ₂ 2).val := by omega
  have h3 : (σ₁ 3).val = (σ₂ 3).val := by omega
  have h4 : (σ₁ 4).val = (σ₂ 4).val := by omega
  have h5 : (σ₁ 5).val = (σ₂ 5).val := by omega
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma exists_perm_of_isPerm6Nat {a b c d e f : ℕ} (h : isPerm6Nat a b c d e f = true) :
    ∃ σ : Equiv.Perm (Fin 6),
      encodePerm σ = code6 a b c d e f ∧
      List.ofFn σ = [a, b, c, d, e, f].map (Fin.ofNat 6) := by
  unfold isPerm6Nat at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩,
    hab⟩, hac⟩, had⟩, hae⟩, haf⟩, hbc⟩, hbd⟩, hbe⟩, hbf⟩,
    hcd⟩, hce⟩, hcf⟩, hde⟩, hdf⟩, hef⟩
  have ha' : a < 6 := lt_six_of_lt6 ha
  have hb' : b < 6 := lt_six_of_lt6 hb
  have hc' : c < 6 := lt_six_of_lt6 hc
  have hd' : d < 6 := lt_six_of_lt6 hd
  have he' : e < 6 := lt_six_of_lt6 he
  have hf' : f < 6 := lt_six_of_lt6 hf
  have hab' : a ≠ b := ne_of_ne6 hab
  have hac' : a ≠ c := ne_of_ne6 hac
  have had' : a ≠ d := ne_of_ne6 had
  have hae' : a ≠ e := ne_of_ne6 hae
  have haf' : a ≠ f := ne_of_ne6 haf
  have hbc' : b ≠ c := ne_of_ne6 hbc
  have hbd' : b ≠ d := ne_of_ne6 hbd
  have hbe' : b ≠ e := ne_of_ne6 hbe
  have hbf' : b ≠ f := ne_of_ne6 hbf
  have hcd' : c ≠ d := ne_of_ne6 hcd
  have hce' : c ≠ e := ne_of_ne6 hce
  have hcf' : c ≠ f := ne_of_ne6 hcf
  have hde' : d ≠ e := ne_of_ne6 hde
  have hdf' : d ≠ f := ne_of_ne6 hdf
  have hef' : e ≠ f := ne_of_ne6 hef
  let g : Fin 6 → Fin 6 := ![⟨a, ha'⟩, ⟨b, hb'⟩, ⟨c, hc'⟩, ⟨d, hd'⟩, ⟨e, he'⟩, ⟨f, hf'⟩]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g, Fin.ext_iff] at hij <;>
      first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  refine ⟨σ, ?_, ?_⟩
  · simp [encodePerm, σ, g]
  · simp [List.ofFn_succ, σ, g, Fin.ofNat, Nat.mod_eq_of_lt, ha', hb', hc', hd', he', hf']

/-! ## Part 5: Kernel verification of the 720 distinct permutations -/

set_option maxRecDepth 4096 in
private lemma houstonNat_length : houstonNat.length = 872 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma sortedCodes_inc : isStrictlyInc (sortNat (permCodes houstonNat)) = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma sortedCodes_length : (sortNat (permCodes houstonNat)).length = 720 := rfl

theorem main_proof :
    ∃ w : List (Fin 6),
      IsSuperpermutation 6 w ∧
      w.length = 872 ∧
      w.length < ∑ k ∈ Finset.Icc 1 6, Nat.factorial k := by
  let w : List (Fin 6) := houstonNat.map (Fin.ofNat 6)
  have hw_len : w.length = 872 := by
    simp [w, houstonNat_length]
  have hlt : w.length < ∑ k ∈ Finset.Icc 1 6, Nat.factorial k := by
    rw [hw_len]
    decide
  refine ⟨w, ?_, hw_len, hlt⟩
  let sorted : List ℕ := sortNat (permCodes houstonNat)
  let Q : Finset ℕ := sorted.toFinset
  let P : Finset ℕ := Finset.univ.image encodePerm
  have hQ_spec : ∀ x ∈ Q, ∃ σ : Equiv.Perm (Fin 6), encodePerm σ = x ∧ List.ofFn σ <:+: w := by
    intro x hx
    have hx_sorted : x ∈ sorted := List.mem_toFinset.mp hx
    have hx_codes : x ∈ permCodes houstonNat := mem_sortNat (permCodes houstonNat) x hx_sorted
    obtain ⟨a, b, c, d, e, f, hperm, rfl, hinf⟩ := mem_permCodes houstonNat x hx_codes
    obtain ⟨σ, hcode, hlist⟩ := exists_perm_of_isPerm6Nat hperm
    refine ⟨σ, hcode, ?_⟩
    rw [hlist]
    exact hinf.map (Fin.ofNat 6)
  have hQP : Q ⊆ P := by
    intro x hx
    obtain ⟨σ, rfl, _⟩ := hQ_spec x hx
    exact Finset.mem_image_of_mem encodePerm (Finset.mem_univ σ)
  have hQ_card : Q.card = 720 := by
    rw [List.toFinset_card_of_nodup (nodup_of_isStrictlyInc sorted sortedCodes_inc)]
    exact sortedCodes_length
  have hP_card : P.card = 720 := by
    rw [Finset.card_image_of_injective _ encodePerm_injective, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have hQP_eq : Q = P := Finset.eq_of_subset_of_card_le hQP (by omega)
  intro σ
  have hmem : encodePerm σ ∈ Q := by
    rw [hQP_eq]
    exact Finset.mem_image_of_mem encodePerm (Finset.mem_univ σ)
  obtain ⟨τ, hτ_eq, hτ_inf⟩ := hQ_spec (encodePerm σ) hmem
  have hστ : τ = σ := encodePerm_injective hτ_eq
  rwa [← hστ]

end OMA.P_oeis_a332089

theorem OMA.solution : type_of% @OMA.S_oeis_a332089.main :=
  OMA.P_oeis_a332089.main_proof
