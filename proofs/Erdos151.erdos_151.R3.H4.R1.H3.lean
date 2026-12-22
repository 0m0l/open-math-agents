import OMAReductions.R_Erdos151_erdos_151_R3_H4_R1
import Mathlib
-- Builds on proofs/Erdos151.erdos_151.R1.H1.R1.H1.lean (lefttosolve main).
-- Originality note: the 46-vertex witness array and the branch-and-bound certificate below are
-- taken, with credit, from that merged chain and from the assembly
-- proofs/Erdos151.erdos_151.lean; the step statement and its assembly are new.

/-!
# Erdős Problem 151, step `R3.H4.R1.H3`: `Erdos151.H m = 11 -> 47 <= m`

`Erdos151.H n` is the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set of size `k`.  Exoo's 46-vertex triangle-free graph (`r3.11.46`) has independence
number at most 10, so `Erdos151.H 46 <= 10`; every triangle-free graph on `m <= 46` vertices embeds
in it by adding isolated vertices, hence `Erdos151.H m <= 10` and `Erdos151.H m = 11` forces
`47 <= m`.

The 46-vertex witness (zero off-diagonal entries of Exoo's colouring, in bit-mask form) and the
branch-and-bound independent-set certificate are taken from the assembly file
`proofs/Erdos151.erdos_151.lean` (which in turn assembles the merged reductions); the reduction
chain module `R_Erdos151_erdos_151_R3` supplies `H_attained`. Credit: step reduction
`Erdos151.erdos_151.R3.H4.R1` (same-problem source path), witness machinery and assembly:
`proofs/Erdos151.erdos_151.lean` (same-problem source path).
-/

namespace H3

open SimpleGraph

/-! ## A branch-and-bound certificate for "no independent set larger than cap". -/

namespace Cert

/-- Branch on whether an independent set contains the first candidate. -/
def bounded {V : Type*} (adj : V → V → Bool) : ℕ → ℕ → List V → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, a :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun b => !adj a b)
      | _, _ => false

theorem bounded_sound {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (fuel cap : ℕ) (xs : List V) (s : Finset V) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset V} {ys : List V} (incl : ∀ x ∈ t, x ∈ ys) : t.card ≤ ys.length := by
    refine (Finset.card_le_card (show t ⊆ ys.toFinset from ?_)).trans ys.toFinset_card_le
    exact fun x hx => List.mem_toFinset.mpr (incl x hx)
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons a tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k+1) tail = true ∧
            bounded adj fuel k (tail.filter fun b => !adj a b) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases ha : a ∈ s
        · have hsmall : (s.erase a).card ≤ k := by
            apply ih k _ (s.erase a) both.2
            · intro x hx
              obtain ⟨hxa, hs⟩ := Finset.mem_erase.mp hx
              apply List.mem_filter.mpr
              exact ⟨(List.mem_cons.mp (mem x hs)).resolve_left hxa, by simp [ind a ha x hs hxa.symm]⟩
            · intro x hx y hy hxy
              exact ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
          have := Finset.card_erase_add_one ha
          omega
        · apply ih (k+1) tail s both.1 _ ind
          intro x hx
          exact (List.mem_cons.mp (mem x hx)).resolve_left (fun he => ha (he ▸ hx))

end Cert
/-! ## Exoo's 46-vertex triangle-free graph. -/

-- Zero off-diagonal entries in Exoo's r3.11.46 coloring, in bit-mask form.
private def adNeighbors : Array Nat := #[
  11683385853442, 275457048785, 6608915021848, 601295461540,
  10449924002822, 2336533725960, 24192494355458, 45093264424970,
  4975753728032, 17592465502241, 35193129861209, 3588722130952,
  2406256493336, 13489569792512, 1409026101349, 8796519137544,
  9931307615266, 121333909680, 53957741289474, 1546259530564,
  21990304059393, 1475388408320, 101470208032, 48395825728002,
  35880727257152, 18764796003590, 9346691629088, 2886226453632,
  85966572176, 23125265743874, 4832047173, 35356177082692,
  4433520101520, 34383072644, 2336745464072, 2214593249288,
  13744204025856, 22009711431713, 52776560781314, 17661123625241,
  573393040, 35236045920357, 210999714116, 17660981125265,
  9758737433152, 2476074075264 ]

private def ad (a b : Fin 46) : Bool := (adNeighbors[a.val]!).testBit b.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_symm : ∀ a b : Fin 46, ad a b = ad b a := by
  decide +kernel

private theorem ad_loopless : ∀ a : Fin 46, ad a a = false := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_no_triangle :
    ∀ a b : Fin 46, ad a b = true → ∀ c : Fin 46, ad a c = true → ad b c = false := by
  decide +kernel

/-- The 46-vertex graph whose edges are the `true` entries of Exoo's colouring. -/
private def G46 : SimpleGraph (Fin 46) where
  Adj a b := ad a b = true
  symm := ⟨by intro a b h; rwa [ad_symm]⟩
  loopless := ⟨by intro a h; exact Bool.noConfusion ((ad_loopless a).symm.trans h)⟩

private theorem G46_triFree : G46.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
  exact Bool.noConfusion ((ad_no_triangle a b hab c hac).symm.trans hbc)

/-- Candidates for the rest of an independent set containing `i` as its least element. -/
private def adTail (i : Fin 46) : List (Fin 46) :=
  (List.finRange 46).filter fun j => decide (i < j) && !ad i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem adTail_cap (i : Fin 46) : Cert.bounded ad 46 9 (adTail i) = true := by
  fin_cases i <;> decide +kernel

/-- No 11 vertices of `G46` are independent. -/
private theorem G46_no_indep11 (T : Finset (Fin 46))
    (hind : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ad a b = false) : T.card ≤ 10 := by
  classical
  by_cases hT : T.Nonempty
  · let i := T.min' hT
    have hi : i ∈ T := T.min'_mem hT
    have hcard : (T.erase i).card ≤ 9 := by
      apply Cert.bounded_sound ad 46 9 (adTail i) _ (adTail_cap i)
      · intro j hj
        obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
        have hlt : i < j := lt_of_le_of_ne (T.min'_le j hjT) hji.symm
        have hnj := hind i hi j hjT hji.symm
        exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hlt, hnj]⟩
      · intro a ha b hb hne
        exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne
    have heq := Finset.card_erase_add_one hi
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

end H3

/-- Step `R3.H4.R1.H3`: `Erdos151.H m = 11` forces `47 <= m`. -/
theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H4_R1.H3 := by
  intro m hm
  by_contra! hm46
  have hle : m ≤ 46 := by omega
  let F : SimpleGraph (Fin m) := H3.G46.comap (Fin.castLE hle)
  have hF_tri : F.CliqueFree 3 := by
    intro t ht
    apply H3.G46_triFree (t.image (Fin.castLE hle))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact ht.isClique ha hb (fun h => huv (by rw [h]))
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), ht.card_eq]
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained F hF_tri
  rw [hm] at hs
  have hcard : (s.image (Fin.castLE hle)).card = 11 := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), hs.card_eq]
  have h10 : (s.image (Fin.castLE hle)).card ≤ 10 := by
    apply H3.G46_no_indep11
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg (Fin.castLE hle) he)))
  omega
