import OMAReductions.R_arxiv_1812_06288_R2
import Mathlib

-- Step arxiv-1812.06288.R2.H1: remove the singleton complements from F; the rest is smaller than Q, each point of Q is avoided by two of its members so lies in at most one, which gives an injection from Q into it when Q has at most 4 points
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_arxiv_1812_06288_R2.H1 := by
  show ∀ (V : Type) [Fintype V] (F : Set (Set V)), 2 ≤ Fintype.card V → F.ncard < Fintype.card V → (∀ x y : V, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∉ L) → 5 ≤ {p : V | ({p} : Set V)ᶜ ∉ F}.ncard
  classical
  intro V _ F hV hF hsep
  by_contra hcon
  have hQ4 : {p : V | ({p} : Set V)ᶜ ∉ F}.ncard ≤ 4 := by omega
  have hFfin : F.Finite := Set.toFinite F
  have hinj : Function.Injective (fun p : V => ({p} : Set V)ᶜ) := by
    intro a b hab
    have h1 : ({a} : Set V) = {b} := compl_injective hab
    exact Set.singleton_injective h1
  have himg_sub : (fun p : V => ({p} : Set V)ᶜ) '' {p : V | ({p} : Set V)ᶜ ∈ F} ⊆ F := by
    rintro L ⟨p, hp, rfl⟩
    exact hp
  have himg_card : ((fun p : V => ({p} : Set V)ᶜ) '' {p : V | ({p} : Set V)ᶜ ∈ F}).ncard
      = {p : V | ({p} : Set V)ᶜ ∈ F}.ncard :=
    Set.ncard_image_of_injective _ hinj
  have hPQ : {p : V | ({p} : Set V)ᶜ ∉ F}.ncard + {p : V | ({p} : Set V)ᶜ ∈ F}.ncard
      = Fintype.card V := by
    have h1 := Set.ncard_add_ncard_compl {p : V | ({p} : Set V)ᶜ ∉ F}
    have h2 : {p : V | ({p} : Set V)ᶜ ∉ F}ᶜ = {p : V | ({p} : Set V)ᶜ ∈ F} := by
      ext p
      simp
    rw [h2, Nat.card_eq_fintype_card] at h1
    exact h1
  have hdiff : (F \ ((fun p : V => ({p} : Set V)ᶜ) '' {p : V | ({p} : Set V)ᶜ ∈ F})).ncard
      + ((fun p : V => ({p} : Set V)ᶜ) '' {p : V | ({p} : Set V)ᶜ ∈ F}).ncard = F.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset himg_sub hFfin
  obtain ⟨Q, hQdef⟩ : ∃ Q : Set V, Q = {p : V | ({p} : Set V)ᶜ ∉ F} := ⟨_, rfl⟩
  obtain ⟨F', hF'def⟩ : ∃ F' : Set (Set V),
      F' = F \ ((fun p : V => ({p} : Set V)ᶜ) '' {p : V | ({p} : Set V)ᶜ ∈ F}) := ⟨_, rfl⟩
  rw [← hQdef] at hQ4 hPQ
  rw [← hF'def] at hdiff
  have hlt : F'.ncard < Q.ncard := by omega
  have hF'fin : F'.Finite := Set.toFinite F'
  have hQfin : Q.Finite := Set.toFinite Q
  have hQmem : ∀ y ∈ Q, ({y} : Set V)ᶜ ∉ F := by
    intro y hy
    rw [hQdef] at hy
    exact hy
  have hF'F : ∀ L ∈ F', L ∈ F := by
    intro L hL
    rw [hF'def] at hL
    exact hL.1
  have hmemF' : ∀ y ∈ Q, ∀ L ∈ F, y ∉ L → L ∈ F' := by
    intro y hy L hL hyL
    rw [hF'def]
    refine ⟨hL, ?_⟩
    rintro ⟨p, hp, hpL⟩
    have hp' : ({p} : Set V)ᶜ ∈ F := hp
    have hpL' : ({p} : Set V)ᶜ = L := hpL
    have hyp : y = p := by
      by_contra hne
      apply hyL
      rw [← hpL']
      exact hne
    rw [← hyp] at hp'
    exact hQmem y hy hp'
  have hsepQ : ∀ y ∈ Q, ∀ x : V, x ≠ y → ∃ L ∈ F', x ∈ L ∧ y ∉ L := by
    intro y hy x hxy
    obtain ⟨L, hL, hxL, hyL⟩ := hsep x y hxy
    exact ⟨L, hmemF' y hy L hL hyL, hxL, hyL⟩
  have htwo : ∀ y ∈ Q, ∃ L1 ∈ F', ∃ L2 ∈ F', L1 ≠ L2 ∧ y ∉ L1 ∧ y ∉ L2 := by
    intro y hy
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hxy⟩ := exists_ne y
    obtain ⟨L1, hL1, hxL1, hyL1⟩ := hsepQ y hy x hxy
    have hex : ∃ x' : V, x' ≠ y ∧ x' ∉ L1 := by
      by_contra hno
      have hno' : ∀ z : V, z ≠ y → z ∈ L1 := by
        intro z hz
        by_contra hzL
        exact hno ⟨z, hz, hzL⟩
      have hL1eq : L1 = ({y} : Set V)ᶜ := by
        ext z
        constructor
        · intro hz hzy
          have hzy' : z = y := hzy
          rw [hzy'] at hz
          exact hyL1 hz
        · intro hz
          exact hno' z hz
      have hin : ({y} : Set V)ᶜ ∈ F := by
        rw [← hL1eq]
        exact hF'F L1 hL1
      exact hQmem y hy hin
    obtain ⟨x', hx'y, hx'L1⟩ := hex
    obtain ⟨L2, hL2, hx'L2, hyL2⟩ := hsepQ y hy x' hx'y
    refine ⟨L1, hL1, L2, hL2, ?_, hyL1, hyL2⟩
    intro h
    rw [h] at hx'L1
    exact hx'L1 hx'L2
  have hQne : Q.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    omega
  obtain ⟨y0, hy0⟩ := hQne
  have hF'2 : 2 ≤ F'.ncard := by
    obtain ⟨L1, hL1, L2, hL2, hne, -, -⟩ := htwo y0 hy0
    have h1 : 1 < F'.ncard := (Set.one_lt_ncard_iff hF'fin).mpr ⟨L1, L2, hL1, hL2, hne⟩
    omega
  have hF'3 : F'.ncard ≤ 3 := by omega
  have hQ3 : 3 ≤ Q.ncard := by omega
  have hone : ∀ y ∈ Q, ∀ M1 ∈ F', ∀ M2 ∈ F', y ∈ M1 → y ∈ M2 → M1 = M2 := by
    intro y hy M1 hM1 M2 hM2 hyM1 hyM2
    by_contra hne
    obtain ⟨L1, hL1, L2, hL2, hne', hyL1, hyL2⟩ := htwo y hy
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard F' {L : Set V | y ∈ L} hF'fin
    have h1 : 1 < (F' ∩ {L : Set V | y ∈ L}).ncard :=
      (Set.one_lt_ncard_iff (hF'fin.subset (fun _ h => h.1))).mpr
        ⟨M1, M2, ⟨hM1, hyM1⟩, ⟨hM2, hyM2⟩, hne⟩
    have h2 : 1 < (F' \ {L : Set V | y ∈ L}).ncard :=
      (Set.one_lt_ncard_iff (hF'fin.subset (fun _ h => h.1))).mpr
        ⟨L1, L2, ⟨hL1, hyL1⟩, ⟨hL2, hyL2⟩, hne'⟩
    omega
  have hcov : ∀ y ∈ Q, ∃ L ∈ F', y ∈ L := by
    intro y hy
    have hz : ∃ z ∈ Q, z ≠ y := by
      have h1 : 1 < Q.ncard := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hQfin).mp h1
      by_cases hay : a = y
      · exact ⟨b, hb, fun hby => hab (hay.trans hby.symm)⟩
      · exact ⟨a, ha, hay⟩
    obtain ⟨z, hzQ, hzy⟩ := hz
    obtain ⟨L, hL, hyL, -⟩ := hsepQ z hzQ y (Ne.symm hzy)
    exact ⟨L, hL, hyL⟩
  choose! s hs1 hs2 using hcov
  have hsinj : Set.InjOn s Q := by
    intro a ha b hb hab
    by_contra hne
    obtain ⟨L, hL, haL, hbL⟩ := hsepQ b hb a hne
    have h1 : L = s a := hone a ha L hL (s a) (hs1 a ha) haL (hs2 a ha)
    apply hbL
    rw [h1, hab]
    exact hs2 b hb
  have hle : Q.ncard ≤ F'.ncard := Set.ncard_le_ncard_of_injOn s hs1 hsinj hF'fin
  omega
