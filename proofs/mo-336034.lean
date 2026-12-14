import OMAStatements.S_mo_336034

/-! ===== MO336034/PoincareMiranda.lean ===== -/

namespace MO336034.PoincareMiranda

open Filter Topology

noncomputable section

/-! ### 1. Finite parity lemmas -/

lemma card_even_of_involution {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card ≤ n →
    ∀ (f : α → α),
      (∀ x ∈ s, f x ∈ s) →
      (∀ x ∈ s, f (f x) = x) →
      (∀ x ∈ s, f x ≠ x) →
      Even s.card
  | 0, s, hle, _, _, _, _ => by
      have hs : s.card = 0 := Nat.le_zero.mp hle
      rw [hs]; exact ⟨0, rfl⟩
  | n + 1, s, hle, f, hmem, hinv, hne => by
      by_cases hempty : s = ∅
      · rw [hempty]; exact ⟨0, rfl⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        let y := f x
        have hy : y ∈ s := hmem x hx
        have hxy : y ≠ x := hne x hx
        let s' := (s.erase x).erase y
        have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
        have hcard : s.card = s'.card + 2 := by
          have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
          have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hy_er
          omega
        have hs'_le : s'.card ≤ n := by omega
        have hmem' : ∀ z ∈ s', f z ∈ s' := by
          intro z hz
          have hz1 : z ≠ y ∧ z ∈ s.erase x := Finset.mem_erase.mp hz
          have hz2 : z ≠ x ∧ z ∈ s := Finset.mem_erase.mp hz1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hz2.2⟩⟩
          · intro heq
            have : f (f z) = f y := congrArg f heq
            rw [hinv z hz2.2, hinv x hx] at this
            exact hz2.1 this
          · intro heq
            have : f (f z) = f x := congrArg f heq
            rw [hinv z hz2.2] at this
            exact hz1.1 this
        have hinv' : ∀ z ∈ s', f (f z) = z := fun z hz =>
          hinv z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        have hne' : ∀ z ∈ s', f z ≠ z := fun z hz =>
          hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        obtain ⟨k, hk⟩ := card_even_of_involution n s' hs'_le f hmem' hinv' hne'
        refine ⟨k + 1, ?_⟩
        omega

def IsPanchromatic {N : ℕ} (v : Fin (N + 1) → Fin (N + 1)) : Prop :=
  ∀ j : Fin (N + 1), ∃ k : Fin (N + 1), v k = j

def IsDoor {N : ℕ} (v : Fin (N + 2) → Fin (N + 2)) (skip : Fin (N + 2)) : Prop :=
  ∀ j : Fin (N + 1), ∃ k : Fin (N + 2), k ≠ skip ∧ v k = j.castSucc

lemma card_doors_mod_two {N : ℕ} (v : Fin (N + 2) → Fin (N + 2)) :
    letI := Classical.decPred (IsDoor v)
    letI := Classical.dec (IsPanchromatic v)
    ((Finset.univ : Finset (Fin (N + 2))).filter (IsDoor v)).card % 2 =
      if IsPanchromatic v then 1 else 0 := by
  classical
  by_cases hpan : IsPanchromatic v
  · rw [if_pos hpan]
    have hsurj : Function.Surjective v := hpan
    have hinj : Function.Injective v := Finite.injective_iff_surjective.mpr hsurj
    obtain ⟨k₀, hk₀⟩ := hsurj (Fin.last (N + 1))
    have hfilt : (Finset.univ : Finset (Fin (N + 2))).filter (IsDoor v) = {k₀} := by
      ext skip
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        have hvne : v skip ≠ Fin.last (N + 1) := by
          rw [← hk₀]
          exact fun h => hne (hinj h)
        have hvlt : (v skip).val < N + 1 := by
          have := (v skip).isLt
          have : (v skip).val ≠ N + 1 := fun h => hvne (Fin.ext h)
          omega
        obtain ⟨k, hk_ne, hk_eq⟩ := hdoor ⟨(v skip).val, hvlt⟩
        have : v k = v skip := Fin.ext (by simpa using congrArg Fin.val hk_eq)
        exact hk_ne (hinj this)
      · intro hskip j
        subst hskip
        obtain ⟨k, hk⟩ := hsurj j.castSucc
        refine ⟨k, ?_, hk⟩
        intro hkk
        have h1 : (v k).val = N + 1 := by rw [hkk, hk₀]; rfl
        have h2 : (v k).val = j.val := by rw [hk]; rfl
        omega
    rw [hfilt, Finset.card_singleton]
  · rw [if_neg hpan]
    by_cases hex : ∃ skip, IsDoor v skip
    · obtain ⟨skip₀, hskip₀⟩ := hex
      have hno_last : ∀ k, v k ≠ Fin.last (N + 1) := by
        intro k hk
        apply hpan
        intro j
        by_cases hj : j = Fin.last (N + 1)
        · exact ⟨k, hj ▸ hk⟩
        · have hjlt : j.val < N + 1 := by
            have := j.isLt
            have : j.val ≠ N + 1 := fun h => hj (Fin.ext h)
            omega
          obtain ⟨m, _, hm⟩ := hskip₀ ⟨j.val, hjlt⟩
          exact ⟨m, Fin.ext (by simpa using congrArg Fin.val hm)⟩
      let w : Fin (N + 2) → Fin (N + 1) := fun k =>
        ⟨(v k).val, by
          have := (v k).isLt
          have hne : (v k).val ≠ N + 1 := fun h => hno_last k (Fin.ext h)
          omega⟩
      have hw_cast : ∀ k, (w k).castSucc = v k := fun k => Fin.ext rfl
      have hlt : Fintype.card (Fin (N + 1)) < Fintype.card (Fin (N + 2)) := by simp
      obtain ⟨k₁, k₂, hne12, hweq⟩ := Fintype.exists_ne_map_eq_of_card_lt w hlt
      have himg1 : (Finset.univ.erase k₁).image w = Finset.univ := by
        ext j
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
        obtain ⟨k, _, hk⟩ := hskip₀ j
        have hwk : w k = j := Fin.ext (by simpa using congrArg Fin.val hk)
        by_cases hkk₁ : k = k₁
        · exact ⟨k₂, hne12.symm, hweq.symm.trans (hkk₁ ▸ hwk)⟩
        · exact ⟨k, hkk₁, hwk⟩
      have hcard_er : (Finset.univ.erase k₁ : Finset (Fin (N + 2))).card =
          ((Finset.univ.erase k₁).image w).card := by
        rw [himg1, Finset.card_erase_of_mem (Finset.mem_univ k₁)]
        simp
      have hinj1 : Set.InjOn w (Finset.univ.erase k₁ : Set (Fin (N + 2))) :=
        Finset.injOn_of_card_image_eq hcard_er.symm
      have hfilt : (Finset.univ : Finset (Fin (N + 2))).filter (IsDoor v) = {k₁, k₂} := by
        ext skip
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          by_contra hnot
          push Not at hnot
          obtain ⟨k, hk_ne, hk_eq⟩ := hdoor (w skip)
          have hwk : w k = w skip := Fin.ext (by simpa using congrArg Fin.val hk_eq)
          by_cases hk1 : k = k₁
          · rw [hk1] at hwk
            have hmem2 : k₂ ∈ (Finset.univ.erase k₁ : Finset (Fin (N + 2))) :=
              Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
            have hmemo : skip ∈ (Finset.univ.erase k₁ : Finset (Fin (N + 2))) :=
              Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩
            exact hnot.2 (hinj1 hmemo hmem2 (hwk.symm.trans hweq))
          · have hmemk : k ∈ (Finset.univ.erase k₁ : Finset (Fin (N + 2))) :=
              Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩
            have hmemo : skip ∈ (Finset.univ.erase k₁ : Finset (Fin (N + 2))) :=
              Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩
            exact hk_ne (hinj1 hmemk hmemo hwk)
        · rintro (hskip | hskip) j
          · rw [hskip]
            have hj : j ∈ (Finset.univ.erase k₁).image w := by rw [himg1]; exact Finset.mem_univ j
            obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hj
            exact ⟨k, (Finset.mem_erase.mp hk).1, by rw [← hw_cast k, hwk]⟩
          · rw [hskip]
            have hj : j ∈ (Finset.univ.erase k₁).image w := by rw [himg1]; exact Finset.mem_univ j
            obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hj
            by_cases hkk2 : k = k₂
            · subst hkk2
              exact ⟨k₁, hne12, by rw [← hw_cast k₁, hweq, hwk]⟩
            · exact ⟨k, hkk2, by rw [← hw_cast k, hwk]⟩
      rw [hfilt, Finset.card_pair hne12]
    · push Not at hex
      have hfilt : (Finset.univ : Finset (Fin (N + 2))).filter (IsDoor v) = ∅ := by
        ext skip; simp [hex skip]
      rw [hfilt]; simp

/-! ### 2. Kuhn triangulation and Kuhn's cubical Sperner lemma -/

abbrev KuhnSimplex (N M : ℕ) := (Fin N → Fin M) × Equiv.Perm (Fin N)

def kuhnVert {N M : ℕ} (a : Fin N → Fin M) (π : Equiv.Perm (Fin N))
    (k : Fin (N + 1)) : Fin N → Fin (M + 1) :=
  fun i => ⟨(a i).val + if (π.symm i).val < k.val then 1 else 0, by
    have := (a i).isLt; split_ifs <;> omega⟩

def cycLeft (N : ℕ) : Equiv.Perm (Fin (N + 1)) where
  toFun r := if h : r.val + 1 < N + 1 then ⟨r.val + 1, h⟩ else ⟨0, Nat.succ_pos N⟩
  invFun r := if h : 0 < r.val then ⟨r.val - 1, by omega⟩ else Fin.last N
  left_inv r := by
    apply Fin.ext
    by_cases h : r.val + 1 < N + 1
    · simp [h]
    · simp [h]; omega
  right_inv r := by
    apply Fin.ext
    by_cases h : 0 < r.val
    · have h1 : r.val - 1 + 1 < N + 1 := by omega
      simp [h, h1]; omega
    · have hr : r.val = 0 := by omega
      simp [hr, Fin.last]

lemma cycLeft_last (N : ℕ) : cycLeft N (Fin.last N) = ⟨0, Nat.succ_pos N⟩ := by
  apply Fin.ext
  simp [cycLeft, Fin.last]

lemma cycLeft_symm_zero (N : ℕ) : (cycLeft N).symm ⟨0, Nat.succ_pos N⟩ = Fin.last N := by
  apply Fin.ext
  simp [cycLeft, Fin.last]

lemma cycLeft_symm_pos (N : ℕ) (r : Fin (N + 1)) (hr : 0 < r.val) :
    ((cycLeft N).symm r).val = r.val - 1 := by
  simp only [cycLeft, Equiv.coe_fn_symm_mk, dif_pos hr]

def snocPerm {N : ℕ} (π₀ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) where
  toFun r := if h : r.val = 0 then Fin.last N else (π₀ ⟨r.val - 1, by omega⟩).castSucc
  invFun i := if h : i.val = N then ⟨0, Nat.succ_pos N⟩ else (π₀.symm ⟨i.val, by omega⟩).succ
  left_inv r := by
    apply Fin.ext
    by_cases h : r.val = 0
    · simp [h, Fin.last]
    · have hlt : (π₀ ⟨r.val - 1, by omega⟩).val < N := (π₀ _).isLt
      have hne : (π₀ ⟨r.val - 1, by omega⟩).val ≠ N := Nat.ne_of_lt hlt
      simp [h, hne]
      omega
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val = N
    · simp [h, Fin.last]
    · simp [h]

lemma snocPerm_zero {N : ℕ} (π₀ : Equiv.Perm (Fin N)) :
    snocPerm π₀ ⟨0, Nat.succ_pos N⟩ = Fin.last N := by
  apply Fin.ext
  simp [snocPerm, Fin.last]

lemma snocPerm_symm_last {N : ℕ} (π₀ : Equiv.Perm (Fin N)) :
    (snocPerm π₀).symm (Fin.last N) = ⟨0, Nat.succ_pos N⟩ := by
  apply Fin.ext
  simp [snocPerm, Fin.last]

lemma snocPerm_symm_castSucc {N : ℕ} (π₀ : Equiv.Perm (Fin N)) (r : Fin N) :
    (snocPerm π₀).symm r.castSucc = (π₀.symm r).succ := by
  apply Fin.ext
  have hne : r.val ≠ N := Nat.ne_of_lt r.isLt
  simp [snocPerm, hne]

lemma kuhnVert_swap_adj {N M : ℕ} (a : Fin N → Fin M) (π : Equiv.Perm (Fin N))
    (k : Fin (N + 1)) (hk0 : 0 < k.val) (hkN : k.val < N) :
    let k₁ : Fin N := ⟨k.val - 1, by omega⟩
    let k₂ : Fin N := ⟨k.val, hkN⟩
    ∀ m : Fin (N + 1), m ≠ k →
      kuhnVert a (π * Equiv.swap k₁ k₂) m = kuhnVert a π m := by
  intro k₁ k₂ m hm
  funext i
  apply Fin.ext
  simp only [kuhnVert]
  have hsymm : (π * Equiv.swap k₁ k₂).symm i = Equiv.swap k₁ k₂ (π.symm i) := by
    simp [Equiv.Perm.mul_def]
  rw [hsymm]
  have hmne : m.val ≠ k.val := fun h => hm (Fin.ext h)
  have hiff : (Equiv.swap k₁ k₂ (π.symm i)).val < m.val ↔ (π.symm i).val < m.val := by
    by_cases h1 : π.symm i = k₁
    · rw [h1, Equiv.swap_apply_left]; simp [k₁, k₂]; omega
    · by_cases h2 : π.symm i = k₂
      · rw [h2, Equiv.swap_apply_right]; simp [k₁, k₂]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp [hiff]

lemma kuhnVert_shift_zero {N M : ℕ} (a : Fin (N + 1) → Fin M) (π : Equiv.Perm (Fin (N + 1)))
    (hstep : (a (π ⟨0, Nat.succ_pos N⟩)).val + 1 < M) :
    let j := π ⟨0, Nat.succ_pos N⟩
    let a' : Fin (N + 1) → Fin M := Function.update a j ⟨(a j).val + 1, hstep⟩
    let π' : Equiv.Perm (Fin (N + 1)) := π * cycLeft N
    ∀ m : Fin (N + 1), kuhnVert a' π' m.castSucc = kuhnVert a π m.succ := by
  intro j a' π' m
  funext i
  apply Fin.ext
  simp only [kuhnVert]
  have hsymm : π'.symm i = (cycLeft N).symm (π.symm i) := by
    simp [π', Equiv.Perm.mul_def]
  rw [hsymm]
  by_cases hij : i = j
  · subst hij
    have hpi : π.symm j = ⟨0, Nat.succ_pos N⟩ := by simp [j]
    rw [hpi, cycLeft_symm_zero]
    have ha' : (a' j).val = (a j).val + 1 := by simp [a']
    rw [ha']
    have hmle : ¬ ((Fin.last N).val < m.castSucc.val) := by
      have := m.isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
    have h0lt : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)).val < m.succ.val := Nat.succ_pos _
    rw [if_neg hmle, if_pos h0lt, add_zero]
  · have ha' : a' i = a i := Function.update_of_ne hij _ _
    rw [ha']
    have hpi_ne : (π.symm i).val ≠ 0 := by
      intro h0
      apply hij
      have : π.symm i = ⟨0, Nat.succ_pos N⟩ := Fin.ext h0
      simpa [j] using congrArg π this
    have hpi_pos : 0 < (π.symm i).val := Nat.pos_of_ne_zero hpi_ne
    rw [cycLeft_symm_pos N (π.symm i) hpi_pos]
    have hiff : (π.symm i).val - 1 < m.castSucc.val ↔ (π.symm i).val < m.succ.val := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    simp only [hiff]

lemma kuhnVert_snoc {N M : ℕ} (hM : 0 < M)
    (a₀ : Fin N → Fin M) (π₀ : Equiv.Perm (Fin N)) (m : Fin (N + 1)) :
    kuhnVert (Fin.snoc (α := fun _ => Fin M) a₀ ⟨M - 1, by omega⟩) (snocPerm π₀) m.succ =
      Fin.snoc (α := fun _ => Fin (M + 1)) (kuhnVert a₀ π₀ m) (Fin.last M) := by
  funext i
  apply Fin.ext
  refine Fin.lastCases ?_ ?_ i
  · dsimp only [kuhnVert]
    rw [Fin.snoc_last, Fin.snoc_last, snocPerm_symm_last]
    have hpos : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)).val < m.succ.val := Nat.succ_pos _
    rw [if_pos hpos]
    simp only [Fin.val_last]
    omega
  · intro r
    dsimp only [kuhnVert]
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, snocPerm_symm_castSucc]
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
    rfl

private def kuhnAllDoors {N M : ℕ} (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2)) :
    Finset (KuhnSimplex (N + 1) M × Fin (N + 2)) :=
  letI := Classical.decPred
    (fun p : KuhnSimplex (N + 1) M × Fin (N + 2) => IsDoor (fun k => c (kuhnVert p.1.1 p.1.2 k)) p.2)
  Finset.univ.filter fun p => IsDoor (fun k => c (kuhnVert p.1.1 p.1.2 k)) p.2

private def kuhnIsBdry {N M : ℕ} (p : KuhnSimplex (N + 1) M × Fin (N + 2)) : Prop :=
  p.2.val = 0 ∧ p.1.2 ⟨0, Nat.succ_pos N⟩ = Fin.last N ∧ (p.1.1 (Fin.last N)).val + 1 = M

private lemma kuhn_allDoors_mod_two {N M : ℕ}
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2)) :
    letI := Classical.decPred
      (fun s : KuhnSimplex (N + 1) M => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))
    (kuhnAllDoors c).card % 2 =
      ((Finset.univ : Finset (KuhnSimplex (N + 1) M)).filter
        (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card % 2 := by
  classical
  let isPan : KuhnSimplex (N + 1) M → Prop :=
    fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k))
  have hsum1 : (kuhnAllDoors c).card =
      ∑ s : KuhnSimplex (N + 1) M,
        ((Finset.univ : Finset (Fin (N + 2))).filter
          (IsDoor (fun k => c (kuhnVert s.1 s.2 k)))).card := by
    have : kuhnAllDoors c = (Finset.univ : Finset (KuhnSimplex (N + 1) M)).biUnion
        (fun s => ((Finset.univ : Finset (Fin (N + 2))).filter
          (IsDoor (fun k => c (kuhnVert s.1 s.2 k)))).map
          ⟨fun k => (s, k), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨s, k⟩
      simp only [kuhnAllDoors, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h; exact ⟨s, k, h, rfl⟩
      · rintro ⟨s', k', h, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      exact Finset.card_map _
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hsum2 : ((Finset.univ : Finset (KuhnSimplex (N + 1) M)).filter isPan).card =
      ∑ s : KuhnSimplex (N + 1) M, if isPan s then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsum1, hsum2, Finset.sum_nat_mod, Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcd := card_doors_mod_two (fun k => c (kuhnVert s.1 s.2 k))
  simpa [isPan] using hcd

private lemma kuhn_no_bad_zero {N M : ℕ}
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2))
    (hM_col : ∀ v (i : Fin (N + 1)), (v i).val = M → (c v).val ≤ i.val)
    {p : KuhnSimplex (N + 1) M × Fin (N + 2)} (hp : p ∈ kuhnAllDoors c)
    (hk0 : p.2.val = 0) (haM : (p.1.1 (p.1.2 ⟨0, Nat.succ_pos N⟩)).val + 1 = M) :
    p.1.2 ⟨0, Nat.succ_pos N⟩ = Fin.last N := by
  classical
  rcases p with ⟨⟨a, π⟩, k⟩
  have hdoor : IsDoor (fun m => c (kuhnVert a π m)) k := (Finset.mem_filter.mp hp).2
  obtain ⟨m, hmne, hmeq⟩ := hdoor (Fin.last N)
  have hmpos : 0 < m.val := by
    have : m.val ≠ 0 := fun h => hmne (Fin.ext (h.trans hk0.symm))
    omega
  let j := π ⟨0, Nat.succ_pos N⟩
  have hvj : (kuhnVert a π m j).val = M := by
    simp only [kuhnVert]
    have hpi : π.symm j = ⟨0, Nat.succ_pos N⟩ := by simp [j]
    rw [hpi]
    change (a j).val + (if (0 : ℕ) < m.val then 1 else 0) = M
    rw [if_pos hmpos]
    exact haM
  have hle := hM_col (kuhnVert a π m) j hvj
  have hval : (c (kuhnVert a π m)).val = N := by
    simpa using congrArg Fin.val hmeq
  have hjlt := j.isLt
  exact Fin.ext (by simp only [Fin.val_last]; omega)

private lemma kuhn_no_bad_last {N M : ℕ}
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2))
    (h0 : ∀ v (i : Fin (N + 1)), (v i).val = 0 → c v ≠ i.castSucc)
    {p : KuhnSimplex (N + 1) M × Fin (N + 2)} (hp : p ∈ kuhnAllDoors c)
    (hkN : p.2.val = N + 1) :
    0 < (p.1.1 (p.1.2 (Fin.last N))).val := by
  classical
  rcases p with ⟨⟨a, π⟩, k⟩
  by_contra hle0
  have ha0 : (a (π (Fin.last N))).val = 0 := Nat.eq_zero_of_not_pos hle0
  have hdoor : IsDoor (fun m => c (kuhnVert a π m)) k := (Finset.mem_filter.mp hp).2
  let j := π (Fin.last N)
  obtain ⟨m, hmne, hmeq⟩ := hdoor j
  have hmlt : m.val < N + 1 := by
    have := m.isLt
    have : m.val ≠ N + 1 := fun h => hmne (Fin.ext (h.trans hkN.symm))
    omega
  have hvj : (kuhnVert a π m j).val = 0 := by
    simp only [kuhnVert]
    have hpi : π.symm j = Fin.last N := by simp [j]
    rw [hpi]
    change (a j).val + (if N < m.val then 1 else 0) = 0
    have hnot : ¬ (N < m.val) := by omega
    rw [if_neg hnot, ha0]
  exact h0 (kuhnVert a π m) j hvj hmeq

private def kuhnTwin (N M : ℕ) :
    KuhnSimplex (N + 1) M × Fin (N + 2) → KuhnSimplex (N + 1) M × Fin (N + 2) :=
  fun p =>
    let a := p.1.1; let π := p.1.2; let k := p.2
    if h0k : k.val = 0 then
      let j := π ⟨0, Nat.succ_pos N⟩
      if hst : (a j).val + 1 < M then
        ((Function.update a j ⟨(a j).val + 1, hst⟩, π * cycLeft N), Fin.last (N + 1))
      else p
    else if hNk : k.val = N + 1 then
      let j := π (Fin.last N)
      if hpos : 0 < (a j).val then
        ((Function.update a j ⟨(a j).val - 1, by have := (a j).isLt; omega⟩,
          π * (cycLeft N).symm), ⟨0, Nat.succ_pos (N + 1)⟩)
      else p
    else
      let k₁ : Fin (N + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
      let k₂ : Fin (N + 1) := ⟨k.val, by have := k.isLt; omega⟩
      ((a, π * Equiv.swap k₁ k₂), k)

private lemma kuhnTwin_zero {N M : ℕ} (a : Fin (N + 1) → Fin M) (π : Equiv.Perm (Fin (N + 1)))
    (k : Fin (N + 2)) (h0k : k.val = 0)
    (hst : (a (π ⟨0, Nat.succ_pos N⟩)).val + 1 < M) :
    kuhnTwin N M ((a, π), k) =
      ((Function.update a (π ⟨0, Nat.succ_pos N⟩)
          ⟨(a (π ⟨0, Nat.succ_pos N⟩)).val + 1, hst⟩,
        π * cycLeft N), Fin.last (N + 1)) := by
  dsimp only [kuhnTwin]; rw [dif_pos h0k, dif_pos hst]

private lemma kuhnTwin_last {N M : ℕ} (a : Fin (N + 1) → Fin M) (π : Equiv.Perm (Fin (N + 1)))
    (k : Fin (N + 2)) (h0k : k.val ≠ 0) (hNk : k.val = N + 1)
    (hpos : 0 < (a (π (Fin.last N))).val) :
    kuhnTwin N M ((a, π), k) =
      ((Function.update a (π (Fin.last N))
          ⟨(a (π (Fin.last N))).val - 1, by have := (a (π (Fin.last N))).isLt; omega⟩,
        π * (cycLeft N).symm), ⟨0, Nat.succ_pos (N + 1)⟩) := by
  dsimp only [kuhnTwin]; rw [dif_neg h0k, dif_pos hNk, dif_pos hpos]

private lemma kuhnTwin_mid {N M : ℕ} (a : Fin (N + 1) → Fin M) (π : Equiv.Perm (Fin (N + 1)))
    (k : Fin (N + 2)) (h0k : k.val ≠ 0) (hNk : k.val ≠ N + 1) :
    kuhnTwin N M ((a, π), k) =
      ((a, π * Equiv.swap ⟨k.val - 1, by have := k.isLt; omega⟩
          ⟨k.val, by have := k.isLt; omega⟩), k) := by
  dsimp only [kuhnTwin]; rw [dif_neg h0k, dif_neg hNk]

private lemma kuhn_intDoors_even {N M : ℕ}
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2))
    (h0 : ∀ v (i : Fin (N + 1)), (v i).val = 0 → c v ≠ i.castSucc)
    (hM_col : ∀ v (i : Fin (N + 1)), (v i).val = M → (c v).val ≤ i.val) :
    letI := Classical.decPred (fun p : KuhnSimplex (N + 1) M × Fin (N + 2) => ¬ kuhnIsBdry p)
    Even ((kuhnAllDoors c).filter (fun p => ¬ kuhnIsBdry p)).card := by
  classical
  let intDoors := (kuhnAllDoors c).filter (fun p => ¬ kuhnIsBdry p)
  suffices Even intDoors.card by convert this
  refine card_even_of_involution intDoors.card intDoors le_rfl (kuhnTwin N M) ?_ ?_ ?_
  · rintro ⟨⟨a, π⟩, k⟩ hp
    have hpall : ((a, π), k) ∈ kuhnAllDoors c := (Finset.mem_filter.mp hp).1
    have hnb : ¬ kuhnIsBdry ((a, π), k) := (Finset.mem_filter.mp hp).2
    have hdoor : IsDoor (fun m => c (kuhnVert a π m)) k := (Finset.mem_filter.mp hpall).2
    by_cases h0k : k.val = 0
    · let j := π ⟨0, Nat.succ_pos N⟩
      have hst : (a j).val + 1 < M := by
        have hlt := (a j).isLt
        by_contra hge
        have heqM : (a j).val + 1 = M := by omega
        have hjlast : j = Fin.last N := kuhn_no_bad_zero c hM_col hpall h0k heqM
        exact hnb ⟨h0k, hjlast, hjlast ▸ heqM⟩
      rw [kuhnTwin_zero a π k h0k hst]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro col
        obtain ⟨m, hmne, hmeq⟩ := hdoor col
        have hmpos : 0 < m.val := by
          have : m.val ≠ 0 := fun h => hmne (Fin.ext (h.trans h0k.symm))
          omega
        let m' : Fin (N + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
        have hm_eq : m'.succ = m := Fin.ext (by simp [m']; omega)
        refine ⟨m'.castSucc, Fin.castSucc_ne_last m', ?_⟩
        dsimp only
        rw [kuhnVert_shift_zero a π hst m', hm_eq]
        exact hmeq
      · intro hb
        have : (Fin.last (N + 1)).val = 0 := hb.1
        simp [Fin.last] at this
    · by_cases hNk : k.val = N + 1
      · let j := π (Fin.last N)
        have hpos : 0 < (a j).val := kuhn_no_bad_last c h0 hpall hNk
        rw [kuhnTwin_last a π k h0k hNk hpos]
        let a' : Fin (N + 1) → Fin M :=
          Function.update a j ⟨(a j).val - 1, by have := (a j).isLt; omega⟩
        let π' : Equiv.Perm (Fin (N + 1)) := π * (cycLeft N).symm
        have hπ'0 : π' ⟨0, Nat.succ_pos N⟩ = j := by
          change π ((cycLeft N).symm ⟨0, Nat.succ_pos N⟩) = j
          rw [cycLeft_symm_zero]
        have ha'j : (a' (π' ⟨0, Nat.succ_pos N⟩)).val + 1 < M := by
          rw [hπ'0]; simp only [a', Function.update_self]; have := (a j).isLt; omega
        have ha_back : Function.update a' (π' ⟨0, Nat.succ_pos N⟩)
            ⟨(a' (π' ⟨0, Nat.succ_pos N⟩)).val + 1, ha'j⟩ = a := by
          funext i
          apply Fin.ext
          by_cases hij : i = j
          · subst hij
            simp only [Function.update_apply, hπ'0, ↓reduceIte, a']
            omega
          · have hne : i ≠ π' ⟨0, Nat.succ_pos N⟩ := by rw [hπ'0]; exact hij
            simp only [Function.update_apply, hne, hij, ↓reduceIte, a']
        have hπ_back : π' * cycLeft N = π := by ext r; simp [π']
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro col
          obtain ⟨m, hmne, hmeq⟩ := hdoor col
          have hmlt : m.val < N + 1 := by
            have := m.isLt
            have : m.val ≠ N + 1 := fun h => hmne (Fin.ext (h.trans hNk.symm))
            omega
          let m' : Fin (N + 1) := ⟨m.val, hmlt⟩
          have hm_eq : m'.castSucc = m := Fin.ext rfl
          refine ⟨m'.succ, by intro h; exact Nat.succ_ne_zero _ (congrArg Fin.val h), ?_⟩
          have hshift := kuhnVert_shift_zero a' π' ha'j m'
          rw [ha_back, hπ_back, hm_eq] at hshift
          change c (kuhnVert a' π' m'.succ) = col.castSucc
          rw [← hshift]
          exact hmeq
        · intro hb
          have h1 : π' ⟨0, Nat.succ_pos N⟩ = Fin.last N := hb.2.1
          have h2 : (a' (Fin.last N)).val + 1 = M := hb.2.2
          rw [h1] at ha'j
          omega
      · have hk0 : 0 < k.val := Nat.pos_of_ne_zero h0k
        have hkN : k.val < N + 1 := by have := k.isLt; omega
        rw [kuhnTwin_mid a π k h0k hNk]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro col
          obtain ⟨m, hmne, hmeq⟩ := hdoor col
          refine ⟨m, hmne, ?_⟩
          dsimp only
          rw [kuhnVert_swap_adj a π k hk0 hkN m hmne]
          exact hmeq
        · intro hb; exact h0k hb.1
  · rintro ⟨⟨a, π⟩, k⟩ hp
    have hpall : ((a, π), k) ∈ kuhnAllDoors c := (Finset.mem_filter.mp hp).1
    have hnb : ¬ kuhnIsBdry ((a, π), k) := (Finset.mem_filter.mp hp).2
    by_cases h0k : k.val = 0
    · let j := π ⟨0, Nat.succ_pos N⟩
      have hst : (a j).val + 1 < M := by
        have hlt := (a j).isLt
        by_contra hge
        have heqM : (a j).val + 1 = M := by omega
        have hjlast : j = Fin.last N := kuhn_no_bad_zero c hM_col hpall h0k heqM
        exact hnb ⟨h0k, hjlast, hjlast ▸ heqM⟩
      rw [kuhnTwin_zero a π k h0k hst]
      have h0last : (Fin.last (N + 1)).val ≠ 0 := by simp [Fin.last]
      have hNlast : (Fin.last (N + 1)).val = N + 1 := by simp [Fin.last]
      have hπlast : (π * cycLeft N) (Fin.last N) = j := by
        change π (cycLeft N (Fin.last N)) = j
        rw [cycLeft_last]
      have hpos' : 0 < (Function.update a j ⟨(a j).val + 1, hst⟩
          ((π * cycLeft N) (Fin.last N))).val := by
        rw [hπlast, Function.update_self]; exact Nat.succ_pos _
      rw [kuhnTwin_last _ _ _ h0last hNlast hpos']
      refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext h0k.symm)
      · funext i
        apply Fin.ext
        by_cases hij : i = j
        · subst hij; simp only [Function.update_apply, hπlast, ↓reduceIte]; omega
        · have hne : i ≠ (π * cycLeft N) (Fin.last N) := by rw [hπlast]; exact hij
          simp only [Function.update_apply, hne, hij, ↓reduceIte]
      · ext r; simp
    · by_cases hNk : k.val = N + 1
      · let j := π (Fin.last N)
        have hpos : 0 < (a j).val := kuhn_no_bad_last c h0 hpall hNk
        rw [kuhnTwin_last a π k h0k hNk hpos]
        have hπ0 : (π * (cycLeft N).symm) ⟨0, Nat.succ_pos N⟩ = j := by
          change π ((cycLeft N).symm ⟨0, Nat.succ_pos N⟩) = j
          rw [cycLeft_symm_zero]
        have hst' : (Function.update a j ⟨(a j).val - 1, by have := (a j).isLt; omega⟩
            ((π * (cycLeft N).symm) ⟨0, Nat.succ_pos N⟩)).val + 1 < M := by
          rw [hπ0, Function.update_self]; dsimp only; have := (a j).isLt; omega
        rw [kuhnTwin_zero _ _ _ rfl hst']
        refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext (by simp [Fin.last, hNk]))
        · funext i
          apply Fin.ext
          by_cases hij : i = j
          · subst hij; simp only [Function.update_apply, hπ0, ↓reduceIte]; omega
          · have hne : i ≠ (π * (cycLeft N).symm) ⟨0, Nat.succ_pos N⟩ := by rw [hπ0]; exact hij
            simp only [Function.update_apply, hne, hij, ↓reduceIte]
        · ext r; simp
      · rw [kuhnTwin_mid a π k h0k hNk, kuhnTwin_mid _ _ k h0k hNk]
        simp [mul_assoc]
  · rintro ⟨⟨a, π⟩, k⟩ hp
    have hpall : ((a, π), k) ∈ kuhnAllDoors c := (Finset.mem_filter.mp hp).1
    have hnb : ¬ kuhnIsBdry ((a, π), k) := (Finset.mem_filter.mp hp).2
    by_cases h0k : k.val = 0
    · let j := π ⟨0, Nat.succ_pos N⟩
      have hst : (a j).val + 1 < M := by
        have hlt := (a j).isLt
        by_contra hge
        have heqM : (a j).val + 1 = M := by omega
        have hjlast : j = Fin.last N := kuhn_no_bad_zero c hM_col hpall h0k heqM
        exact hnb ⟨h0k, hjlast, hjlast ▸ heqM⟩
      rw [kuhnTwin_zero a π k h0k hst]
      intro heq
      have hk_eq := congrArg (fun p => p.2.val) heq
      simp [Fin.last, h0k] at hk_eq
    · by_cases hNk : k.val = N + 1
      · let j := π (Fin.last N)
        have hpos : 0 < (a j).val := kuhn_no_bad_last c h0 hpall hNk
        rw [kuhnTwin_last a π k h0k hNk hpos]
        intro heq
        have hk_eq := congrArg (fun p => p.2.val) heq
        simp [hNk] at hk_eq
      · have hkN : k.val < N + 1 := by have := k.isLt; omega
        let k₁ : Fin (N + 1) := ⟨k.val - 1, by omega⟩
        let k₂ : Fin (N + 1) := ⟨k.val, hkN⟩
        rw [kuhnTwin_mid a π k h0k hNk]
        intro heq
        have hπ_eq : π * Equiv.swap k₁ k₂ = π := congrArg (fun p => p.1.2) heq
        have hsw1 : Equiv.swap k₁ k₂ = 1 := by
          simpa using congrArg (fun g => π⁻¹ * g) hπ_eq
        have hne12 : k₁ ≠ k₂ := by
          intro h
          have := congrArg Fin.val h
          simp [k₁, k₂] at this
          omega
        have := congrArg (fun g : Equiv.Perm (Fin (N + 1)) => g k₁) hsw1
        simp [Equiv.swap_apply_left] at this
        exact hne12.symm this

private lemma kuhn_bdryDoors_card {N M : ℕ} (hM : 0 < M)
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2))
    (hM_col : ∀ v (i : Fin (N + 1)), (v i).val = M → (c v).val ≤ i.val) :
    let snocU : (Fin N → Fin (M + 1)) → (Fin (N + 1) → Fin (M + 1)) :=
      fun u => Fin.snoc (α := fun _ => Fin (M + 1)) u (Fin.last M)
    let c' : (Fin N → Fin (M + 1)) → Fin (N + 1) := fun u =>
      ⟨(c (snocU u)).val, by
        have hv : (snocU u (Fin.last N)).val = M := by
          simp only [snocU, Fin.snoc_last, Fin.val_last]
        have hle := hM_col (snocU u) (Fin.last N) hv
        simp only [Fin.val_last] at hle
        omega⟩
    letI := Classical.decPred (fun p : KuhnSimplex (N + 1) M × Fin (N + 2) => kuhnIsBdry p)
    letI := Classical.decPred
      (fun s : KuhnSimplex N M => IsPanchromatic (fun m => c' (kuhnVert s.1 s.2 m)))
    ((kuhnAllDoors c).filter kuhnIsBdry).card =
      ((Finset.univ : Finset (KuhnSimplex N M)).filter
        (fun s => IsPanchromatic (fun m => c' (kuhnVert s.1 s.2 m)))).card := by
  classical
  intro snocU c'
  let snocA : (Fin N → Fin M) → (Fin (N + 1) → Fin M) :=
    fun a₀ => Fin.snoc (α := fun _ => Fin M) a₀ ⟨M - 1, by omega⟩
  let liftBdry : KuhnSimplex N M → KuhnSimplex (N + 1) M × Fin (N + 2) :=
    fun s => ((snocA s.1, snocPerm s.2), ⟨0, Nat.succ_pos (N + 1)⟩)
  symm
  refine Finset.card_bij (fun s _ => liftBdry s) ?_ ?_ ?_
  · intro ⟨a₀, π₀⟩ hs
    have hpan0 : IsPanchromatic (fun m => c' (kuhnVert a₀ π₀ m)) :=
      (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro col
      obtain ⟨m, hm⟩ := hpan0 col
      refine ⟨m.succ, by intro h; exact Nat.succ_ne_zero _ (congrArg Fin.val h), ?_⟩
      change c (kuhnVert (snocA a₀) (snocPerm π₀) m.succ) = col.castSucc
      rw [kuhnVert_snoc hM a₀ π₀ m]
      apply Fin.ext
      simpa [c', snocU] using congrArg Fin.val hm
    · refine ⟨rfl, snocPerm_zero π₀, ?_⟩
      change (snocA a₀ (Fin.last N)).val + 1 = M
      simp only [snocA, Fin.snoc_last]; omega
  · intro ⟨a₁, π₁⟩ _ ⟨a₂, π₂⟩ _ heq
    have ha : snocA a₁ = snocA a₂ := congrArg (fun p => p.1.1) heq
    have hπ : snocPerm π₁ = snocPerm π₂ := congrArg (fun p => p.1.2) heq
    refine Prod.ext ?_ ?_
    · funext i
      simpa [snocA] using congrFun ha i.castSucc
    · ext r
      have h1 := congrArg (fun g : Equiv.Perm (Fin (N + 1)) => g r.succ) hπ
      have hne : r.succ.val ≠ 0 := Nat.succ_ne_zero _
      have h2 : (π₁ r).castSucc = (π₂ r).castSucc := by
        simpa [snocPerm, hne] using h1
      exact congrArg Fin.val (Fin.castSucc_injective N h2)
  · rintro ⟨⟨a, π⟩, k⟩ hb
    have hball : ((a, π), k) ∈ kuhnAllDoors c := (Finset.mem_filter.mp hb).1
    have hisb : kuhnIsBdry ((a, π), k) := (Finset.mem_filter.mp hb).2
    have hdoor : IsDoor (fun m => c (kuhnVert a π m)) k := (Finset.mem_filter.mp hball).2
    let a₀ : Fin N → Fin M := fun i => a i.castSucc
    have hπ0_eq : π ⟨0, Nat.succ_pos N⟩ = Fin.last N := hisb.2.1
    let π₀ : Equiv.Perm (Fin N) :=
      { toFun := fun r => ⟨(π r.succ).val, by
          have hlt := (π r.succ).isLt
          have hne : π r.succ ≠ Fin.last N := by
            rw [← hπ0_eq]
            exact fun h => Nat.succ_ne_zero _ (congrArg Fin.val (π.injective h))
          have : (π r.succ).val ≠ N := fun h => hne (Fin.ext h)
          omega⟩
        invFun := fun i => ⟨(π.symm i.castSucc).val - 1, by
          have hlt := (π.symm i.castSucc).isLt
          have hne : π.symm i.castSucc ≠ ⟨0, Nat.succ_pos N⟩ := by
            intro h
            have h1 : i.castSucc = Fin.last N := by
              calc i.castSucc = π (π.symm i.castSucc) := (π.apply_symm_apply _).symm
                _ = π ⟨0, Nat.succ_pos N⟩ := congrArg π h
                _ = Fin.last N := hπ0_eq
            exact Fin.castSucc_ne_last i h1
          have : (π.symm i.castSucc).val ≠ 0 := fun h => hne (Fin.ext h)
          omega⟩
        left_inv := fun r => by
          apply Fin.ext
          have hcs : (⟨(π r.succ).val, by
              have hlt := (π r.succ).isLt
              have hne : π r.succ ≠ Fin.last N := by
                rw [← hπ0_eq]
                exact fun h => Nat.succ_ne_zero _ (congrArg Fin.val (π.injective h))
              have : (π r.succ).val ≠ N := fun h => hne (Fin.ext h)
              omega⟩ : Fin N).castSucc = π r.succ := Fin.ext rfl
          change (π.symm _).val - 1 = r.val
          rw [hcs, Equiv.symm_apply_apply]
          simp
        right_inv := fun i => by
          apply Fin.ext
          have hpos : 0 < (π.symm i.castSucc).val := by
            by_contra h0'
            have h0eq : π.symm i.castSucc = ⟨0, Nat.succ_pos N⟩ :=
              Fin.ext (Nat.eq_zero_of_not_pos h0')
            have h1 : i.castSucc = Fin.last N := by
              calc i.castSucc = π (π.symm i.castSucc) := (π.apply_symm_apply _).symm
                _ = π ⟨0, Nat.succ_pos N⟩ := congrArg π h0eq
                _ = Fin.last N := hπ0_eq
            exact Fin.castSucc_ne_last i h1
          have hsucc : (⟨(π.symm i.castSucc).val - 1, by
              have := (π.symm i.castSucc).isLt; omega⟩ : Fin N).succ = π.symm i.castSucc :=
            Fin.ext (by simp; omega)
          change (π _).val = i.val
          rw [hsucc, Equiv.apply_symm_apply]
          rfl }
    have ha_eq : snocA a₀ = a := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · apply Fin.ext
        simp only [snocA, Fin.snoc_last]
        have hM1 : (a (Fin.last N)).val + 1 = M := hisb.2.2
        omega
      · intro r; simp [snocA, a₀]
    have hπ_eq : snocPerm π₀ = π := by
      ext r
      by_cases hr0 : r.val = 0
      · have hr : r = ⟨0, Nat.succ_pos N⟩ := Fin.ext hr0
        rw [hr, hπ0_eq, snocPerm_zero]
      · have hsucc : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin N).succ = r :=
          Fin.ext (by simp; omega)
        change (if h : r.val = 0 then Fin.last N else (π₀ ⟨r.val - 1, by omega⟩).castSucc).val = (π r).val
        rw [dif_neg hr0]
        change (π (⟨r.val - 1, _⟩ : Fin N).succ).val = (π r).val
        rw [hsucc]
    refine ⟨(a₀, π₀), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro col
      obtain ⟨m, hmne, hmeq⟩ := hdoor col
      have hmpos : 0 < m.val := by
        have : m.val ≠ 0 := fun h => hmne (Fin.ext (h.trans hisb.1.symm))
        omega
      let m' : Fin (N + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
      have hm_eq : m'.succ = m := Fin.ext (by simp [m']; omega)
      refine ⟨m', ?_⟩
      have hsn := kuhnVert_snoc hM a₀ π₀ m'
      change kuhnVert (snocA a₀) (snocPerm π₀) m'.succ = snocU (kuhnVert a₀ π₀ m') at hsn
      rw [ha_eq, hπ_eq, hm_eq] at hsn
      apply Fin.ext
      have hval : (c (kuhnVert a π m)).val = col.val := by
        simpa using congrArg Fin.val hmeq
      rw [hsn] at hval
      exact hval
    · exact Prod.ext (Prod.ext ha_eq hπ_eq) (Fin.ext hisb.1.symm)

/-- Kuhn's cubical Sperner lemma: the number of panchromatic Kuhn simplices is odd. -/
theorem kuhn_sperner :
    ∀ (N M : ℕ), 0 < M →
    ∀ (c : (Fin N → Fin (M + 1)) → Fin (N + 1)),
      (∀ v (i : Fin N), (v i).val = 0 → c v ≠ i.castSucc) →
      (∀ v (i : Fin N), (v i).val = M → (c v).val ≤ i.val) →
      letI := Classical.decPred (fun s : KuhnSimplex N M => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))
      Odd ((Finset.univ : Finset (KuhnSimplex N M)).filter
        (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card
  | 0, M, _, c, _, _ => by
      classical
      have hcard : ((Finset.univ : Finset (KuhnSimplex 0 M)).filter
          (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card = 1 := by
        have huniv : (Finset.univ : Finset (KuhnSimplex 0 M)).filter
            (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k))) = Finset.univ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro j
          refine ⟨⟨0, Nat.zero_lt_one⟩, Fin.ext ?_⟩
          have h1 := (c (kuhnVert s.1 s.2 ⟨0, Nat.zero_lt_one⟩)).isLt
          have h2 := j.isLt
          omega
        rw [huniv, Finset.card_univ]
        simp [KuhnSimplex]
      rw [hcard]; exact ⟨0, rfl⟩
  | N + 1, M, hM, c, h0, hM_col => by
      classical
      have hmod1 := kuhn_allDoors_mod_two c
      have hpart : (kuhnAllDoors c).card =
          ((kuhnAllDoors c).filter kuhnIsBdry).card +
          ((kuhnAllDoors c).filter (fun p => ¬ kuhnIsBdry p)).card := by
        have hunion := Finset.filter_union_filter_not_eq kuhnIsBdry (kuhnAllDoors c)
        have hdisj := Finset.disjoint_filter_filter_not (kuhnAllDoors c) (kuhnAllDoors c) kuhnIsBdry
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hint_even : Even ((kuhnAllDoors c).filter (fun p => ¬ kuhnIsBdry p)).card := by
        convert kuhn_intDoors_even c h0 hM_col
      let snocU : (Fin N → Fin (M + 1)) → (Fin (N + 1) → Fin (M + 1)) :=
        fun u => Fin.snoc (α := fun _ => Fin (M + 1)) u (Fin.last M)
      let c' : (Fin N → Fin (M + 1)) → Fin (N + 1) := fun u =>
        ⟨(c (snocU u)).val, by
          have hv : (snocU u (Fin.last N)).val = M := by
            simp only [snocU, Fin.snoc_last, Fin.val_last]
          have hle := hM_col (snocU u) (Fin.last N) hv
          simp only [Fin.val_last] at hle
          omega⟩
      have hcard_bdry : ((kuhnAllDoors c).filter kuhnIsBdry).card =
          ((Finset.univ : Finset (KuhnSimplex N M)).filter
            (fun s => IsPanchromatic (fun m => c' (kuhnVert s.1 s.2 m)))).card := by
        convert kuhn_bdryDoors_card hM c hM_col
      have hc'0 : ∀ u (i : Fin N), (u i).val = 0 → c' u ≠ i.castSucc := by
        intro u i hui heq
        have hv : (snocU u i.castSucc).val = 0 := by
          simp only [snocU, Fin.snoc_castSucc]; exact hui
        apply h0 (snocU u) i.castSucc hv
        apply Fin.ext
        simpa [c'] using congrArg Fin.val heq
      have hc'M : ∀ u (i : Fin N), (u i).val = M → (c' u).val ≤ i.val := by
        intro u i hui
        have hv : (snocU u i.castSucc).val = M := by
          simp only [snocU, Fin.snoc_castSucc]; exact hui
        simpa [c'] using hM_col (snocU u) i.castSucc hv
      have hIH : Odd ((Finset.univ : Finset (KuhnSimplex N M)).filter
          (fun s => IsPanchromatic (fun m => c' (kuhnVert s.1 s.2 m)))).card := by
        convert kuhn_sperner N M hM c' hc'0 hc'M
      obtain ⟨r, hr⟩ := hint_even
      obtain ⟨q, hq⟩ := hIH
      have hall_odd : (kuhnAllDoors c).card % 2 = 1 := by
        rw [hpart, hcard_bdry, hr, hq]; omega
      rw [hall_odd] at hmod1
      have hodd' : Odd ((Finset.univ : Finset (KuhnSimplex (N + 1) M)).filter
          (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card :=
        Nat.odd_iff.mpr hmod1.symm
      convert hodd'

/-! ### 3. Finite- and infinite-dimensional Poincaré–Miranda theorems -/

abbrev HilbertCube := ℕ → Set.Icc (0 : ℝ) 1

private def gridPt (N M : ℕ) (hM : 0 < M) (v : Fin N → Fin (M + 1)) :
    Fin N → Set.Icc (0 : ℝ) 1 :=
  fun i => ⟨((v i).val : ℝ) / (M : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (by exact_mod_cast hM)]
      exact_mod_cast Nat.le_of_lt_succ (v i).isLt⟩

theorem poincare_miranda_fin (N : ℕ)
    (f : Fin N → (Fin N → Set.Icc (0 : ℝ) 1) → ℝ)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_zero : ∀ i x, (x i : ℝ) = 0 → f i x ≤ 0)
    (hf_one : ∀ i x, (x i : ℝ) = 1 → 0 ≤ f i x) :
    ∃ x : Fin N → Set.Icc (0 : ℝ) 1, ∀ i, f i x = 0 := by
  classical
  have hstep : ∀ m : ℕ,
      ∃ (x : Fin N → Set.Icc (0 : ℝ) 1)
        (uPos : Fin N → (Fin N → Set.Icc (0 : ℝ) 1))
        (uNeg : Fin N → Set.Icc (0 : ℝ) 1),
      (∀ i, dist (uPos i) x ≤ 1 / ((m : ℝ) + 1)) ∧
      dist uNeg x ≤ 1 / ((m : ℝ) + 1) ∧
      (∀ i, 0 < f i (uPos i) + (1 / ((m : ℝ) + 1)) * (2 * (uPos i i : ℝ) - 1)) ∧
      (∀ i, f i uNeg + (1 / ((m : ℝ) + 1)) * (2 * (uNeg i : ℝ) - 1) ≤ 0) := by
    intro m
    let M : ℕ := m + 1
    have hM : 0 < M := Nat.succ_pos m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let fε : Fin N → (Fin N → Set.Icc (0 : ℝ) 1) → ℝ :=
      fun i y => f i y + ε * (2 * (y i : ℝ) - 1)
    let hasPos (v : Fin N → Fin (M + 1)) : Prop :=
      ∃ i : ℕ, ∃ hi : i < N, 0 < fε ⟨i, hi⟩ (gridPt N M hM v)
    let c : (Fin N → Fin (M + 1)) → Fin (N + 1) := fun v =>
      if h : hasPos v then
        ⟨Nat.find h, by have := (Nat.find_spec h).1; omega⟩
      else Fin.last N
    have hc_zero : ∀ v (i : Fin N), (v i).val = 0 → c v ≠ i.castSucc := by
      intro v i hvi heq
      have hgv : (gridPt N M hM v i : ℝ) = 0 := by simp [gridPt, hvi]
      have hneg : fε i (gridPt N M hM v) < 0 := by
        have h1 := hf_zero i (gridPt N M hM v) hgv
        simp only [fε, hgv]
        linarith
      by_cases h : hasPos v
      · simp only [c, dif_pos h] at heq
        have hval : Nat.find h = i.val := congrArg Fin.val heq
        obtain ⟨hi, hpos⟩ := Nat.find_spec h
        have hfin : (⟨Nat.find h, hi⟩ : Fin N) = i := Fin.ext hval
        rw [hfin] at hpos
        linarith
      · simp only [c, dif_neg h] at heq
        exact Fin.castSucc_ne_last i heq.symm
    have hc_M : ∀ v (i : Fin N), (v i).val = M → (c v).val ≤ i.val := by
      intro v i hvi
      have hgv : (gridPt N M hM v i : ℝ) = 1 := by
        simp only [gridPt, hvi]
        exact div_self (by positivity)
      have hpos : 0 < fε i (gridPt N M hM v) := by
        have h1 := hf_one i (gridPt N M hM v) hgv
        simp only [fε, hgv]
        linarith
      have hex : hasPos v := ⟨i.val, i.isLt, hpos⟩
      simp only [c, dif_pos hex]
      exact Nat.find_min' hex ⟨i.isLt, hpos⟩
    have hodd := kuhn_sperner N M hM c hc_zero hc_M
    have hpos_card : 0 < ((Finset.univ : Finset (KuhnSimplex N M)).filter
        (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card := by
      obtain ⟨q, hq⟩ := hodd; omega
    obtain ⟨⟨a, π⟩, hs⟩ := Finset.card_pos.mp hpos_card
    have hpan : IsPanchromatic (fun k => c (kuhnVert a π k)) := (Finset.mem_filter.mp hs).2
    let x := gridPt N M hM (kuhnVert a π ⟨0, Nat.succ_pos N⟩)
    have hdist_vert : ∀ k : Fin (N + 1),
        dist (gridPt N M hM (kuhnVert a π k)) x ≤ ε := by
      intro k
      rw [dist_pi_le_iff hε.le]
      intro j
      change |(((kuhnVert a π k j).val : ℝ) / (M : ℝ)) -
        (((kuhnVert a π ⟨0, Nat.succ_pos N⟩ j).val : ℝ) / (M : ℝ))| ≤ ε
      simp only [kuhnVert, Nat.not_lt_zero, ↓reduceIte, add_zero]
      have hM_cast : (M : ℝ) = (m : ℝ) + 1 := by simp [M]
      rw [hM_cast]
      by_cases hlt : (π.symm j).val < k.val
      · simp only [hlt, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
        rw [abs_of_nonneg (by positivity)]
      · simp only [hlt, ↓reduceIte, add_zero, sub_self, abs_zero]
        exact hε.le
    have hchoosePos : ∀ i : Fin N, ∃ k : Fin (N + 1), c (kuhnVert a π k) = i.castSucc :=
      fun i => hpan i.castSucc
    choose kPos hkPos using hchoosePos
    obtain ⟨kNeg, hkNeg⟩ := hpan (Fin.last N)
    refine ⟨x, fun i => gridPt N M hM (kuhnVert a π (kPos i)),
      gridPt N M hM (kuhnVert a π kNeg),
      fun i => hdist_vert (kPos i), hdist_vert kNeg, ?_, ?_⟩
    · intro i
      have hci := hkPos i
      by_cases hex : hasPos (kuhnVert a π (kPos i))
      · simp only [c, dif_pos hex] at hci
        have hval : Nat.find hex = i.val := congrArg Fin.val hci
        obtain ⟨hi, hpos⟩ := Nat.find_spec hex
        have hfin : (⟨Nat.find hex, hi⟩ : Fin N) = i := Fin.ext hval
        rw [hfin] at hpos
        exact hpos
      · simp only [c, dif_neg hex] at hci
        exact (Fin.castSucc_ne_last i hci.symm).elim
    · intro i
      have hcN := hkNeg
      by_cases hex : hasPos (kuhnVert a π kNeg)
      · simp only [c, dif_pos hex] at hcN
        have hval := congrArg Fin.val hcN
        have hlt := (Nat.find_spec hex).1
        simp only [Fin.val_last] at hval
        omega
      · by_contra hgt
        push Not at hgt
        exact hex ⟨i.val, i.isLt, hgt⟩
  choose xSeq uPosSeq uNegSeq hdPos hdNeg hfPos hfNeg using hstep
  obtain ⟨x, _, φ, hφ_mono, hx_lim⟩ := isCompact_univ.tendsto_subseq (fun m => Set.mem_univ (xSeq m))
  have hε_lim : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ_mono.tendsto_atTop
  refine ⟨x, fun i => ?_⟩
  have huPos_lim : Tendsto (fun k => uPosSeq (φ k) i) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds] at hx_lim ⊢
    intro δ hδ
    have h1 := hx_lim (δ / 2) (half_pos hδ)
    have h2 := (Metric.tendsto_nhds.mp hε_lim) (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with k hk1 hk2
    have hle : dist (uPosSeq (φ k) i) (xSeq (φ k)) ≤ 1 / ((φ k : ℝ) + 1) := hdPos (φ k) i
    have hlt2 : 1 / ((φ k : ℝ) + 1) < δ / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
      exact hk2
    calc dist (uPosSeq (φ k) i) x
        ≤ dist (uPosSeq (φ k) i) (xSeq (φ k)) + dist (xSeq (φ k)) x := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt hle hlt2) hk1
      _ = δ := add_halves δ
  have huNeg_lim : Tendsto (fun k => uNegSeq (φ k)) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds] at hx_lim ⊢
    intro δ hδ
    have h1 := hx_lim (δ / 2) (half_pos hδ)
    have h2 := (Metric.tendsto_nhds.mp hε_lim) (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with k hk1 hk2
    have hle : dist (uNegSeq (φ k)) (xSeq (φ k)) ≤ 1 / ((φ k : ℝ) + 1) := hdNeg (φ k)
    have hlt2 : 1 / ((φ k : ℝ) + 1) < δ / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
      exact hk2
    calc dist (uNegSeq (φ k)) x
        ≤ dist (uNegSeq (φ k)) (xSeq (φ k)) + dist (xSeq (φ k)) x := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt hle hlt2) hk1
      _ = δ := add_halves δ
  have hge0 : 0 ≤ f i x := by
    have hlim : Tendsto (fun k => f i (uPosSeq (φ k) i) +
        (1 / ((φ k : ℝ) + 1)) * (2 * (uPosSeq (φ k) i i : ℝ) - 1)) atTop
        (𝓝 (f i x + 0 * (2 * (x i : ℝ) - 1))) := by
      refine ((hf_cont i).tendsto x |>.comp huPos_lim).add ?_
      refine hε_lim.mul ?_
      have hcoord : Continuous (fun y : Fin N → Set.Icc (0 : ℝ) 1 => (y i : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply i)
      exact (tendsto_const_nhds.mul ((hcoord.tendsto x).comp huPos_lim)).sub tendsto_const_nhds
    simp only [zero_mul, add_zero] at hlim
    exact ge_of_tendsto' hlim (fun k => (hfPos (φ k) i).le)
  have hle0 : f i x ≤ 0 := by
    have hlim : Tendsto (fun k => f i (uNegSeq (φ k)) +
        (1 / ((φ k : ℝ) + 1)) * (2 * (uNegSeq (φ k) i : ℝ) - 1)) atTop
        (𝓝 (f i x + 0 * (2 * (x i : ℝ) - 1))) := by
      refine ((hf_cont i).tendsto x |>.comp huNeg_lim).add ?_
      refine hε_lim.mul ?_
      have hcoord : Continuous (fun y : Fin N → Set.Icc (0 : ℝ) 1 => (y i : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply i)
      exact (tendsto_const_nhds.mul ((hcoord.tendsto x).comp huNeg_lim)).sub tendsto_const_nhds
    simp only [zero_mul, add_zero] at hlim
    exact le_of_tendsto' hlim (fun k => hfNeg (φ k) i)
  linarith

/-- Infinite-dimensional Poincaré–Miranda theorem on the Hilbert cube `[0, 1]^ℕ`. -/
theorem poincare_miranda_hilbert
    (g : ℕ → HilbertCube → ℝ)
    (hg_cont : ∀ n, Continuous (g n))
    (hg_zero : ∀ n x, (x n : ℝ) = 0 → g n x ≤ 0)
    (hg_one : ∀ n x, (x n : ℝ) = 1 → 0 ≤ g n x) :
    ∃ x : HilbertCube, ∀ n, g n x = 0 := by
  let Z : ℕ → Set HilbertCube := fun N => {x | ∀ n < N, g n x = 0}
  have hZ_closed : ∀ N, IsClosed (Z N) := by
    intro N
    have : Z N = ⋂ n : Fin N, (g n.val) ⁻¹' {0} := by
      ext x; simp [Z, Fin.forall_iff]
    rw [this]
    exact isClosed_iInter fun n => isClosed_singleton.preimage (hg_cont n.val)
  have hZ_compact : ∀ N, IsCompact (Z N) := fun N => (hZ_closed N).isCompact
  have hZ_nonempty : ∀ N, (Z N).Nonempty := by
    intro N
    let emb : (Fin N → Set.Icc (0 : ℝ) 1) → HilbertCube :=
      fun y n => if h : n < N then y ⟨n, h⟩ else ⟨0, by norm_num⟩
    have hemb_cont : Continuous emb := by
      refine continuous_pi fun n => ?_
      by_cases h : n < N
      · simpa [emb, h] using continuous_apply (⟨n, h⟩ : Fin N)
      · simpa [emb, h] using continuous_const
    obtain ⟨y, hy⟩ := poincare_miranda_fin N (fun i y => g i.val (emb y))
      (fun i => (hg_cont i.val).comp hemb_cont)
      (fun i y hy0 => hg_zero i.val (emb y) (by simpa [emb, i.isLt] using hy0))
      (fun i y hy1 => hg_one i.val (emb y) (by simpa [emb, i.isLt] using hy1))
    refine ⟨emb y, fun n hn => ?_⟩
    exact hy ⟨n, hn⟩
  have hZ_dir : Directed (· ⊇ ·) Z := by
    intro N₁ N₂
    refine ⟨max N₁ N₂, ?_, ?_⟩
    · intro x hx n hn; exact hx n (lt_of_lt_of_le hn (le_max_left _ _))
    · intro x hx n hn; exact hx n (lt_of_lt_of_le hn (le_max_right _ _))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Z hZ_dir hZ_nonempty hZ_compact hZ_closed
  exact ⟨x, fun n => Set.mem_iInter.mp hx (n + 1) n (Nat.lt_succ_self n)⟩

end

end MO336034.PoincareMiranda

/-! ===== MO336034/OracleCode.lean ===== -/

namespace MO336034.Codes

open OMA.S_mo_336034

/-! ### Explicit countable AST for `Nat.RecursiveIn {g}` -/

inductive OracleCode : Type
  | zero
  | succ
  | left
  | right
  | oracle
  | pair (c₁ c₂ : OracleCode)
  | comp (c₁ c₂ : OracleCode)
  | prec (c₁ c₂ : OracleCode)
  | rfind (c : OracleCode)
  deriving DecidableEq

def encodeCode : OracleCode → ℕ
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .oracle => 4
  | .pair c₁ c₂ => 5 + 4 * Nat.pair (encodeCode c₁) (encodeCode c₂)
  | .comp c₁ c₂ => 6 + 4 * Nat.pair (encodeCode c₁) (encodeCode c₂)
  | .prec c₁ c₂ => 7 + 4 * Nat.pair (encodeCode c₁) (encodeCode c₂)
  | .rfind c => 8 + 4 * encodeCode c

lemma encodeCode_injective : Function.Injective encodeCode := by
  intro a b
  induction a generalizing b with
  | zero => cases b <;> simp [encodeCode] <;> omega
  | succ => cases b <;> simp [encodeCode] <;> omega
  | left => cases b <;> simp [encodeCode] <;> omega
  | right => cases b <;> simp [encodeCode] <;> omega
  | oracle => cases b <;> simp [encodeCode] <;> omega
  | pair a₁ a₂ ih₁ ih₂ =>
      cases b with
      | pair b₁ b₂ =>
          intro h
          simp only [encodeCode] at h
          have hp : Nat.pair (encodeCode a₁) (encodeCode a₂) =
              Nat.pair (encodeCode b₁) (encodeCode b₂) := by omega
          have h1 : encodeCode a₁ = encodeCode b₁ := by
            simpa [Nat.unpair_pair] using congrArg (fun k => (Nat.unpair k).1) hp
          have h2 : encodeCode a₂ = encodeCode b₂ := by
            simpa [Nat.unpair_pair] using congrArg (fun k => (Nat.unpair k).2) hp
          rw [ih₁ h1, ih₂ h2]
      | _ => intro h; simp [encodeCode] at h; try omega
  | comp a₁ a₂ ih₁ ih₂ =>
      cases b with
      | comp b₁ b₂ =>
          intro h
          simp only [encodeCode] at h
          have hp : Nat.pair (encodeCode a₁) (encodeCode a₂) =
              Nat.pair (encodeCode b₁) (encodeCode b₂) := by omega
          have h1 : encodeCode a₁ = encodeCode b₁ := by
            simpa [Nat.unpair_pair] using congrArg (fun k => (Nat.unpair k).1) hp
          have h2 : encodeCode a₂ = encodeCode b₂ := by
            simpa [Nat.unpair_pair] using congrArg (fun k => (Nat.unpair k).2) hp
          rw [ih₁ h1, ih₂ h2]
      | _ => intro h; simp [encodeCode] at h; try omega
  | prec a₁ a₂ ih₁ ih₂ =>
      cases b with
      | prec b₁ b₂ =>
          intro h
          simp only [encodeCode] at h
          have hp : Nat.pair (encodeCode a₁) (encodeCode a₂) =
              Nat.pair (encodeCode b₁) (encodeCode b₂) := by omega
          have h1 : encodeCode a₁ = encodeCode b₁ := by
            simpa [Nat.unpair_pair] using congrArg (fun k => (Nat.unpair k).1) hp
          have h2 : encodeCode a₂ = encodeCode b₂ := by
            simpa [Nat.unpair_pair] using congrArg (fun k => (Nat.unpair k).2) hp
          rw [ih₁ h1, ih₂ h2]
      | _ => intro h; simp [encodeCode] at h; try omega
  | rfind a ih =>
      cases b with
      | rfind b =>
          intro h
          simp only [encodeCode] at h
          exact congrArg OracleCode.rfind (ih (by omega))
      | _ => intro h; simp [encodeCode] at h; try omega

noncomputable instance : Countable OracleCode :=
  Function.Injective.countable encodeCode_injective

def evalCode : OracleCode → (ℕ →. ℕ) → (ℕ →. ℕ)
  | .zero, _ => fun _ => 0
  | .succ, _ => Nat.succ
  | .left, _ => fun n => (Nat.unpair n).1
  | .right, _ => fun n => (Nat.unpair n).2
  | .oracle, g => g
  | .pair c₁ c₂, g => fun n => Nat.pair <$> evalCode c₁ g n <*> evalCode c₂ g n
  | .comp c₁ c₂, g => fun n => evalCode c₂ g n >>= evalCode c₁ g
  | .prec c₁ c₂, g => fun p =>
      let (a, n) := Nat.unpair p
      n.rec (evalCode c₁ g a) fun y IH => do
        let i ← IH
        evalCode c₂ g (Nat.pair a (Nat.pair y i))
  | .rfind c, g => fun a =>
      Nat.rfind fun n => (fun m => decide (m = 0)) <$> evalCode c g (Nat.pair a n)

lemma evalCode_recursiveIn (c : OracleCode) (g : ℕ →. ℕ) :
    Nat.RecursiveIn {g} (evalCode c g) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle => exact .oracle g rfl
  | pair c₁ c₂ ih₁ ih₂ => exact .pair ih₁ ih₂
  | comp c₁ c₂ ih₁ ih₂ => exact .comp ih₁ ih₂
  | prec c₁ c₂ ih₁ ih₂ => exact .prec ih₁ ih₂
  | rfind c ih => exact .rfind ih

theorem turingReducible_iff_exists_code {f g : ℕ →. ℕ} :
    TuringReducible f g ↔ ∃ c : OracleCode, evalCode c g = f := by
  rw [TuringReducible, RecursiveIn.iff_nat]
  constructor
  · intro hf
    induction hf with
    | zero => exact ⟨.zero, rfl⟩
    | succ => exact ⟨.succ, rfl⟩
    | left => exact ⟨.left, rfl⟩
    | right => exact ⟨.right, rfl⟩
    | oracle h hh =>
        rw [Set.mem_singleton_iff.mp hh]
        exact ⟨.oracle, rfl⟩
    | pair _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨c₁, rfl⟩
        rcases ih₂ with ⟨c₂, rfl⟩
        exact ⟨.pair c₁ c₂, rfl⟩
    | comp _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨c₁, rfl⟩
        rcases ih₂ with ⟨c₂, rfl⟩
        exact ⟨.comp c₁ c₂, rfl⟩
    | prec _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨c₁, rfl⟩
        rcases ih₂ with ⟨c₂, rfl⟩
        exact ⟨.prec c₁ c₂, rfl⟩
    | rfind _ ih =>
        rcases ih with ⟨c, rfl⟩
        exact ⟨.rfind c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact evalCode_recursiveIn c g

/-! ### Helper membership lemmas for `Part` monad operations -/

private lemma mem_map_op_iff {α β : Type} (f : α → β) (o : Part α) (b : β) :
    b ∈ (f <$> o) ↔ ∃ a ∈ o, f a = b :=
  Part.mem_map_iff f

private lemma mem_bind_op_iff (o : Part ℕ) (f : ℕ →. ℕ) (b : ℕ) :
    b ∈ (o >>= f) ↔ ∃ a ∈ o, b ∈ f a :=
  Part.mem_bind_iff

private lemma mem_bind_part_iff (o : Part ℕ) (f : ℕ → Part ℕ) (b : ℕ) :
    b ∈ (o >>= f) ↔ ∃ a ∈ o, b ∈ f a :=
  Part.mem_bind_iff

private lemma mem_rfind_eval (f : ℕ →. ℕ) (a m : ℕ) :
    m ∈ Nat.rfind (fun n => (fun w => decide (w = 0)) <$> f (Nat.pair a n)) ↔
      (∃ w ∈ f (Nat.pair a m), decide (w = 0) = true) ∧
      ∀ k < m, ∃ w ∈ f (Nat.pair a k), decide (w = 0) = false := by
  let p : ℕ →. Bool := fun n => (fun w => decide (w = 0)) <$> f (Nat.pair a n)
  change m ∈ Nat.rfind p ↔ _
  rw [Nat.mem_rfind]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_map_op_iff _ _ _).mp h1, fun k hk => (mem_map_op_iff _ _ _).mp (h2 hk)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_map_op_iff _ _ _).mpr h1, fun {k} hk => (mem_map_op_iff _ _ _).mpr (h2 k hk)⟩

private lemma mem_pair_seq_iff (o₁ o₂ : Part ℕ) (v : ℕ) :
    v ∈ (Nat.pair <$> o₁ <*> o₂) ↔ ∃ a ∈ o₁, ∃ b ∈ o₂, Nat.pair a b = v := by
  change v ∈ Part.bind (Part.map Nat.pair o₁) (fun f => Part.map f o₂) ↔ _
  rw [Part.mem_bind_iff]
  constructor
  · rintro ⟨f, hf, hv⟩
    rw [Part.mem_map_iff] at hf hv
    rcases hf with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Nat.pair a, Part.mem_map_iff _ |>.mpr ⟨a, ha, rfl⟩,
      Part.mem_map_iff _ |>.mpr ⟨b, hb, rfl⟩⟩

/-! ### Monotonicity and finite-use property of `evalCode` -/

def OracleLe (g₁ g₂ : ℕ →. ℕ) : Prop :=
  ∀ i v, v ∈ g₁ i → v ∈ g₂ i

lemma evalCode_mono {g₁ g₂ : ℕ →. ℕ} (hle : OracleLe g₁ g₂) (c : OracleCode) :
    ∀ n v, v ∈ evalCode c g₁ n → v ∈ evalCode c g₂ n := by
  induction c with
  | zero | succ | left | right => intro n v hv; exact hv
  | oracle => intro n v hv; exact hle n v hv
  | pair c₁ c₂ ih₁ ih₂ =>
      intro n v hv
      simp only [evalCode] at hv ⊢
      rw [mem_pair_seq_iff] at hv ⊢
      rcases hv with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ih₁ n a ha, b, ih₂ n b hb, rfl⟩
  | comp c₁ c₂ ih₁ ih₂ =>
      intro n v hv
      simp only [evalCode] at hv ⊢
      rw [mem_bind_op_iff] at hv ⊢
      rcases hv with ⟨w, hw, hv⟩
      exact ⟨w, ih₂ n w hw, ih₁ w v hv⟩
  | prec c₁ c₂ ih₁ ih₂ =>
      intro p v hv
      rcases h : Nat.unpair p with ⟨a, m⟩
      simp only [evalCode, h] at hv ⊢
      clear h
      induction m generalizing v with
      | zero => exact ih₁ a v hv
      | succ y ihy =>
          change v ∈ ((Nat.rec (motive := fun _ => Part ℕ) (evalCode c₁ g₁ a)
            (fun y' IH => IH >>= fun i => evalCode c₂ g₁ (Nat.pair a (Nat.pair y' i))) y) >>=
            fun i => evalCode c₂ g₁ (Nat.pair a (Nat.pair y i))) at hv
          change v ∈ ((Nat.rec (motive := fun _ => Part ℕ) (evalCode c₁ g₂ a)
            (fun y' IH => IH >>= fun i => evalCode c₂ g₂ (Nat.pair a (Nat.pair y' i))) y) >>=
            fun i => evalCode c₂ g₂ (Nat.pair a (Nat.pair y i)))
          rw [mem_bind_part_iff] at hv ⊢
          rcases hv with ⟨w, hw, hv⟩
          exact ⟨w, ihy w hw, ih₂ (Nat.pair a (Nat.pair y w)) v hv⟩
  | rfind c ih =>
      intro a m hm
      simp only [evalCode] at hm ⊢
      rw [mem_rfind_eval] at hm ⊢
      refine ⟨?_, ?_⟩
      · rcases hm.1 with ⟨w, hw, hdec⟩
        exact ⟨w, ih (Nat.pair a m) w hw, hdec⟩
      · intro k hk
        rcases hm.2 k hk with ⟨w, hw, hdec⟩
        exact ⟨w, ih (Nat.pair a k) w hw, hdec⟩

def finOracle (τ : List Bool) : ℕ →. ℕ :=
  fun i => if h : i < τ.length then Part.some (τ[i].toNat) else Part.none

lemma initialSegment_length (p : ℕ → Bool) (L : ℕ) :
    (initialSegment p L).length = L := by
  simp [initialSegment]

lemma initialSegment_getElem (p : ℕ → Bool) (L i : ℕ) (hi : i < (initialSegment p L).length) :
    (initialSegment p L)[i] = p i := by
  simp [initialSegment]

lemma finOracle_le_pathOracle {τ : List Bool} {p : ℕ → Bool}
    (h : initialSegment p τ.length = τ) :
    OracleLe (finOracle τ) (pathOracle p) := by
  intro i v hv
  simp only [finOracle] at hv
  split_ifs at hv with hi
  · rw [Part.mem_some_iff] at hv
    subst hv
    have hget : τ[i] = p i := by
      have hi' : i < (initialSegment p τ.length).length := by simpa [initialSegment_length] using hi
      have := initialSegment_getElem p τ.length i hi'
      simpa [h] using this
    simp [pathOracle, hget]
  · simp at hv

lemma finOracle_mono_length (p : ℕ → Bool) {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) :
    OracleLe (finOracle (initialSegment p L₁)) (finOracle (initialSegment p L₂)) := by
  intro i v hv
  simp only [finOracle, initialSegment_length] at hv ⊢
  split_ifs at hv with hi1
  · have hi2 : i < L₂ := lt_of_lt_of_le hi1 hle
    rw [dif_pos hi2]
    rw [Part.mem_some_iff] at hv ⊢
    simpa [initialSegment_getElem] using hv
  · simp at hv

theorem evalCode_finite_use (c : OracleCode) (p : ℕ → Bool) :
    ∀ n v, v ∈ evalCode c (pathOracle p) n →
      ∃ L : ℕ, v ∈ evalCode c (finOracle (initialSegment p L)) n := by
  induction c with
  | zero | succ | left | right =>
      intro n v hv
      exact ⟨0, hv⟩
  | oracle =>
      intro n v hv
      refine ⟨n + 1, ?_⟩
      simp only [evalCode, pathOracle, Part.mem_some_iff] at hv
      simp only [evalCode, finOracle, initialSegment_length, Nat.lt_succ_self, ↓reduceDIte,
        initialSegment_getElem, Part.mem_some_iff]
      exact hv
  | pair c₁ c₂ ih₁ ih₂ =>
      intro n v hv
      simp only [evalCode] at hv
      rw [mem_pair_seq_iff] at hv
      rcases hv with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨L₁, hL₁⟩ := ih₁ n a ha
      obtain ⟨L₂, hL₂⟩ := ih₂ n b hb
      refine ⟨max L₁ L₂, ?_⟩
      simp only [evalCode]
      rw [mem_pair_seq_iff]
      exact ⟨a, evalCode_mono (finOracle_mono_length p (le_max_left _ _)) c₁ n a hL₁,
        b, evalCode_mono (finOracle_mono_length p (le_max_right _ _)) c₂ n b hL₂, rfl⟩
  | comp c₁ c₂ ih₁ ih₂ =>
      intro n v hv
      simp only [evalCode] at hv
      rw [mem_bind_op_iff] at hv
      rcases hv with ⟨w, hw, hv⟩
      obtain ⟨L₂, hL₂⟩ := ih₂ n w hw
      obtain ⟨L₁, hL₁⟩ := ih₁ w v hv
      refine ⟨max L₁ L₂, ?_⟩
      simp only [evalCode]
      rw [mem_bind_op_iff]
      exact ⟨w, evalCode_mono (finOracle_mono_length p (le_max_right _ _)) c₂ n w hL₂,
        evalCode_mono (finOracle_mono_length p (le_max_left _ _)) c₁ w v hL₁⟩
  | prec c₁ c₂ ih₁ ih₂ =>
      intro q v hv
      rcases h : Nat.unpair q with ⟨a, m⟩
      simp only [evalCode, h] at hv
      let precStep (g : ℕ →. ℕ) : ℕ → Part ℕ :=
        fun k => Nat.rec (motive := fun _ => Part ℕ) (evalCode c₁ g a)
          (fun y IH => IH >>= fun i => evalCode c₂ g (Nat.pair a (Nat.pair y i))) k
      have hmono_rec : ∀ (g₁ g₂ : ℕ →. ℕ), OracleLe g₁ g₂ →
          ∀ (k : ℕ) u, u ∈ precStep g₁ k → u ∈ precStep g₂ k := by
        intro g₁ g₂ hle k
        induction k with
        | zero => exact evalCode_mono hle c₁ a
        | succ z ihz =>
            intro u hu
            change u ∈ (precStep g₁ z >>= fun i => evalCode c₂ g₁ (Nat.pair a (Nat.pair z i))) at hu
            change u ∈ (precStep g₂ z >>= fun i => evalCode c₂ g₂ (Nat.pair a (Nat.pair z i)))
            rw [mem_bind_part_iff] at hu ⊢
            rcases hu with ⟨w', hw', hu'⟩
            exact ⟨w', ihz w' hw', evalCode_mono hle c₂ _ u hu'⟩
      have hrec : ∀ (k : ℕ) u, u ∈ precStep (pathOracle p) k →
          ∃ L : ℕ, u ∈ precStep (finOracle (initialSegment p L)) k := by
        intro k
        induction k with
        | zero => intro u hu0; exact ih₁ a u hu0
        | succ y ihy =>
            intro u huy
            change u ∈ (precStep (pathOracle p) y >>=
              fun i => evalCode c₂ (pathOracle p) (Nat.pair a (Nat.pair y i))) at huy
            rw [mem_bind_part_iff] at huy
            rcases huy with ⟨w, hw, hu2⟩
            obtain ⟨L₁, hL₁⟩ := ihy w hw
            obtain ⟨L₂, hL₂⟩ := ih₂ (Nat.pair a (Nat.pair y w)) u hu2
            refine ⟨max L₁ L₂, ?_⟩
            change u ∈ (precStep (finOracle (initialSegment p (max L₁ L₂))) y >>=
              fun i => evalCode c₂ (finOracle (initialSegment p (max L₁ L₂))) (Nat.pair a (Nat.pair y i)))
            rw [mem_bind_part_iff]
            exact ⟨w, hmono_rec _ _ (finOracle_mono_length p (le_max_left _ _)) y w hL₁,
              evalCode_mono (finOracle_mono_length p (le_max_right _ _)) c₂ _ u hL₂⟩
      obtain ⟨L, hL⟩ := hrec m v hv
      refine ⟨L, ?_⟩
      simpa only [evalCode, h] using hL
  | rfind c ih =>
      intro a m hm
      simp only [evalCode] at hm
      rw [mem_rfind_eval] at hm
      rcases hm.1 with ⟨w₀, hw₀, hdec₀⟩
      obtain ⟨L₀, hL₀⟩ := ih (Nat.pair a m) w₀ hw₀
      have hbelow : ∀ k : ℕ, k ≤ m →
          ∃ L : ℕ, ∀ j < k, ∃ w, w ∈ evalCode c (finOracle (initialSegment p L)) (Nat.pair a j) ∧
            decide (w = 0) = false := by
        intro k
        induction k with
        | zero => intro _; exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
        | succ k ihk =>
            intro hle
            obtain ⟨L₁, hL₁⟩ := ihk (Nat.le_of_succ_le hle)
            rcases hm.2 k hle with ⟨wk, hwk, hdeck⟩
            obtain ⟨L₂, hL₂⟩ := ih (Nat.pair a k) wk hwk
            refine ⟨max L₁ L₂, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rcases hL₁ j hlt with ⟨wj, hwj, hdecj⟩
              exact ⟨wj, evalCode_mono (finOracle_mono_length p (le_max_left _ _)) c _ wj hwj, hdecj⟩
            · exact ⟨wk, evalCode_mono (finOracle_mono_length p (le_max_right _ _)) c _ wk hL₂, hdeck⟩
      obtain ⟨L₁, hL₁⟩ := hbelow m le_rfl
      refine ⟨max L₀ L₁, ?_⟩
      simp only [evalCode]
      rw [mem_rfind_eval]
      refine ⟨?_, ?_⟩
      · exact ⟨w₀, evalCode_mono (finOracle_mono_length p (le_max_left _ _)) c _ w₀ hL₀, hdec₀⟩
      · intro k hk
        rcases hL₁ k hk with ⟨wk, hwk, hdeck⟩
        exact ⟨wk, evalCode_mono (finOracle_mono_length p (le_max_right _ _)) c _ wk hwk, hdeck⟩

theorem evalCode_finite_use_finset (c : OracleCode) (p : ℕ → Bool)
    (S : Finset ℕ) (vals : ℕ → ℕ) (L₀ : ℕ)
    (hS : ∀ n ∈ S, vals n ∈ evalCode c (pathOracle p) n) :
    ∃ L ≥ L₀, ∀ n ∈ S, vals n ∈ evalCode c (finOracle (initialSegment p L)) n := by
  classical
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨L₀, le_rfl, fun n hn => by simp at hn⟩
  · intro a s _ ih hS
    obtain ⟨L₁, hL₁_ge, hL₁⟩ := ih (fun n hn => hS n (Finset.mem_insert_of_mem hn))
    obtain ⟨L₂, hL₂⟩ := evalCode_finite_use c p a (vals a) (hS a (Finset.mem_insert_self a s))
    refine ⟨max L₁ L₂, le_trans hL₁_ge (le_max_left _ _), fun n hn => ?_⟩
    rcases Finset.mem_insert.mp hn with hna | hns
    · rw [hna]
      exact evalCode_mono (finOracle_mono_length p (le_max_right _ _)) c a (vals a) hL₂
    · exact evalCode_mono (finOracle_mono_length p (le_max_left _ _)) c n (vals n) (hL₁ n hns)

end MO336034.Codes

/-! ===== MO336034/SignedDigit.lean ===== -/

namespace MO336034.SignedDigit

open Filter Topology OMA.S_mo_336034 MO336034.PoincareMiranda

noncomputable section

/-! ### 1. Signed-digit (redundant binary) representation of `[0, 1]` -/

def digitVal (b₀ b₁ : Bool) : ℕ :=
  b₀.toNat + b₁.toNat

lemma digitVal_le_two (b₀ b₁ : Bool) : digitVal b₀ b₁ ≤ 2 := by
  cases b₀ <;> cases b₁ <;> decide

def rho (b : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, (digitVal (b (2 * k)) (b (2 * k + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 2)

lemma geom_half_summable (shift : ℕ) : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + shift)) := by
  have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + shift)) =
      fun k => (1 / 2 : ℝ) ^ shift * (1 / 2 : ℝ) ^ k := by
    funext k; rw [pow_add, mul_comm]
  rw [h2]
  exact h1.mul_left _

lemma tsum_geom_half (shift : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + shift)) = 2 * (1 / 2 : ℝ) ^ shift := by
  have h2 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + shift)) =
      fun k => (1 / 2 : ℝ) ^ shift * (1 / 2 : ℝ) ^ k := by
    funext k; rw [pow_add, mul_comm]
  rw [h2, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma rho_term_nonneg (b : ℕ → Bool) (k : ℕ) :
    0 ≤ (digitVal (b (2 * k)) (b (2 * k + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
  positivity

lemma rho_term_le (b : ℕ → Bool) (k : ℕ) :
    (digitVal (b (2 * k)) (b (2 * k + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 2) ≤
      (1 / 2 : ℝ) ^ (k + 1) := by
  have hd : (digitVal (b (2 * k)) (b (2 * k + 1)) : ℝ) ≤ 2 := by
    exact_mod_cast digitVal_le_two _ _
  calc (digitVal (b (2 * k)) (b (2 * k + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 2)
      ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

lemma rho_summable (b : ℕ → Bool) :
    Summable (fun k : ℕ => (digitVal (b (2 * k)) (b (2 * k + 1)) : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) :=
  Summable.of_nonneg_of_le (rho_term_nonneg b) (rho_term_le b) (geom_half_summable 1)

lemma rho_nonneg (b : ℕ → Bool) : 0 ≤ rho b :=
  tsum_nonneg (rho_term_nonneg b)

lemma rho_le_one (b : ℕ → Bool) : rho b ≤ 1 := by
  calc rho b ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
        (rho_summable b).tsum_le_tsum (rho_term_le b) (geom_half_summable 1)
    _ = 2 * (1 / 2 : ℝ) ^ 1 := tsum_geom_half 1
    _ = 1 := by norm_num

lemma rho_mono {b₁ b₂ : ℕ → Bool} (h : ∀ j, (b₁ j).toNat ≤ (b₂ j).toNat) :
    rho b₁ ≤ rho b₂ := by
  refine (rho_summable b₁).tsum_le_tsum (fun k => ?_) (rho_summable b₂)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := h (2 * k)
  have h2 := h (2 * k + 1)
  have : digitVal (b₁ (2 * k)) (b₁ (2 * k + 1)) ≤ digitVal (b₂ (2 * k)) (b₂ (2 * k + 1)) := by
    simp only [digitVal]; omega
  exact_mod_cast this

lemma continuous_rho : Continuous rho := by
  refine continuous_tsum (fun k => ?_) (geom_half_summable 1) (fun k b => ?_)
  · refine Continuous.mul ?_ continuous_const
    have h1 : Continuous (fun b : ℕ → Bool => ((b (2 * k)).toNat : ℝ)) :=
      (continuous_of_discreteTopology (f := fun x : Bool => (x.toNat : ℝ))).comp
        (continuous_apply (2 * k))
    have h2 : Continuous (fun b : ℕ → Bool => ((b (2 * k + 1)).toNat : ℝ)) :=
      (continuous_of_discreteTopology (f := fun x : Bool => (x.toNat : ℝ))).comp
        (continuous_apply (2 * k + 1))
    have hadd := h1.add h2
    exact hadd.congr fun b => by simp [digitVal, Nat.cast_add]
  · rw [Real.norm_eq_abs, abs_of_nonneg (rho_term_nonneg b k)]
    exact rho_term_le b k

/-! ### 2. Exact interval endpoints `rhoLo` / `rhoHi` and integer numerators `numLo` / `numHi` -/

def extendBits (s : List Bool) (fill : Bool) : ℕ → Bool :=
  fun j => if h : j < s.length then s[j] else fill

def rhoLo (s : List Bool) : ℝ := rho (extendBits s false)
def rhoHi (s : List Bool) : ℝ := rho (extendBits s true)

def numLo (s : List Bool) : ℕ :=
  (∑ k ∈ Finset.range (s.length / 2),
    digitVal (s.getD (2 * k) false) (s.getD (2 * k + 1) false) * 2 ^ (s.length / 2 - k)) +
  if s.length % 2 = 1 then (s.getD (s.length - 1) false).toNat else 0

def numHi (s : List Bool) : ℕ :=
  numLo s + if s.length % 2 = 0 then 4 else 3

lemma rhoLo_eq_numLo (s : List Bool) :
    rhoLo s = (numLo s : ℝ) * (1 / 2 : ℝ) ^ (s.length / 2 + 2) := by
  let m := s.length / 2
  have hsplit := (rho_summable (extendBits s false)).sum_add_tsum_nat_add (m + 1)
  have htail : (∑' k : ℕ, (digitVal (extendBits s false (2 * (k + (m + 1))))
      (extendBits s false (2 * (k + (m + 1)) + 1)) : ℝ) *
      (1 / 2 : ℝ) ^ (k + (m + 1) + 2)) = 0 := by
    have hzero : (fun k : ℕ => (digitVal (extendBits s false (2 * (k + (m + 1))))
        (extendBits s false (2 * (k + (m + 1)) + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + (m + 1) + 2)) = fun _ => 0 := by
      funext k
      have h1 : ¬ (2 * (k + (m + 1)) < s.length) := by omega
      have h2 : ¬ (2 * (k + (m + 1)) + 1 < s.length) := by omega
      simp [extendBits, h1, h2, digitVal]
    rw [hzero, tsum_zero]
  have hrho : rhoLo s = ∑ k ∈ Finset.range (m + 1),
      (digitVal (extendBits s false (2 * k)) (extendBits s false (2 * k + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + 2) := by
    unfold rhoLo rho
    rw [← hsplit, htail, add_zero]
  rw [hrho, Finset.sum_range_succ]
  have hsum_eq : (∑ k ∈ Finset.range m,
      (digitVal (extendBits s false (2 * k)) (extendBits s false (2 * k + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + 2)) =
      ((∑ k ∈ Finset.range m,
        digitVal (s.getD (2 * k) false) (s.getD (2 * k + 1) false) * 2 ^ (m - k)) : ℕ) *
        (1 / 2 : ℝ) ^ (m + 2) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < m := Finset.mem_range.mp hk
    have h1 : 2 * k < s.length := by omega
    have h2 : 2 * k + 1 < s.length := by omega
    have hg1 : extendBits s false (2 * k) = s.getD (2 * k) false := by
      simp [extendBits, h1, List.getD_eq_getElem?_getD]
    have hg2 : extendBits s false (2 * k + 1) = s.getD (2 * k + 1) false := by
      simp [extendBits, h2, List.getD_eq_getElem?_getD]
    rw [hg1, hg2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    congr 1
    have hexp : m + 2 = (m - k) + (k + 2) := by omega
    rw [hexp, pow_add (1 / 2 : ℝ) (m - k) (k + 2), ← mul_assoc]
    have hcancel : (2 : ℝ) ^ (m - k) * (1 / 2 : ℝ) ^ (m - k) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hcancel, one_mul]
  have hlast : (digitVal (extendBits s false (2 * m)) (extendBits s false (2 * m + 1)) : ℝ) *
      (1 / 2 : ℝ) ^ (m + 2) =
      ((if s.length % 2 = 1 then (s.getD (s.length - 1) false).toNat else 0 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ (m + 2) := by
    congr 1
    have h2 : ¬ (2 * m + 1 < s.length) := by omega
    by_cases hodd : s.length % 2 = 1
    · have h1 : 2 * m < s.length := by omega
      have hlt1 : s.length - 1 < s.length := by omega
      have heq : 2 * m = s.length - 1 := by omega
      have hg1 : extendBits s false (2 * m) = s.getD (s.length - 1) false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
        simp only [extendBits, heq, dif_pos hlt1]
      have hg2 : extendBits s false (2 * m + 1) = false := by
        simp only [extendBits, h2, ↓reduceDIte]
      rw [hg1, hg2]
      simp [hodd, digitVal]
    · have h1 : ¬ (2 * m < s.length) := by omega
      simp [hodd, extendBits, h1, h2, digitVal]
  rw [hsum_eq, hlast, ← add_mul]
  simp only [numLo, Nat.cast_add, m]

lemma rhoHi_eq_numHi (s : List Bool) :
    rhoHi s = (numHi s : ℝ) * (1 / 2 : ℝ) ^ (s.length / 2 + 2) := by
  let m := s.length / 2
  have hsplit := (rho_summable (extendBits s true)).sum_add_tsum_nat_add (m + 1)
  have htail : (∑' k : ℕ, (digitVal (extendBits s true (2 * (k + (m + 1))))
      (extendBits s true (2 * (k + (m + 1)) + 1)) : ℝ) *
      (1 / 2 : ℝ) ^ (k + (m + 1) + 2)) = 2 * (1 / 2 : ℝ) ^ (m + 2) := by
    have hfun : (fun k : ℕ => (digitVal (extendBits s true (2 * (k + (m + 1))))
        (extendBits s true (2 * (k + (m + 1)) + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + (m + 1) + 2)) =
        fun k : ℕ => (1 / 2 : ℝ) ^ (k + (m + 2)) := by
      funext k
      have h1 : ¬ (2 * (k + (m + 1)) < s.length) := by omega
      have h2 : ¬ (2 * (k + (m + 1)) + 1 < s.length) := by omega
      simp only [extendBits, h1, h2, ↓reduceDIte, digitVal, Bool.toNat_true, Nat.reduceAdd,
        Nat.cast_ofNat]
      have hexp : k + (m + 1) + 2 = (k + (m + 2)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hfun, tsum_geom_half (m + 2)]
  have hrho : rhoHi s = (∑ k ∈ Finset.range (m + 1),
      (digitVal (extendBits s true (2 * k)) (extendBits s true (2 * k + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + 2)) + 2 * (1 / 2 : ℝ) ^ (m + 2) := by
    unfold rhoHi rho
    rw [← hsplit, htail]
  have hrhoLo := rhoLo_eq_numLo s
  have hsplitLo := (rho_summable (extendBits s false)).sum_add_tsum_nat_add (m + 1)
  have htailLo : (∑' k : ℕ, (digitVal (extendBits s false (2 * (k + (m + 1))))
      (extendBits s false (2 * (k + (m + 1)) + 1)) : ℝ) *
      (1 / 2 : ℝ) ^ (k + (m + 1) + 2)) = 0 := by
    have hzero : (fun k : ℕ => (digitVal (extendBits s false (2 * (k + (m + 1))))
        (extendBits s false (2 * (k + (m + 1)) + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + (m + 1) + 2)) = fun _ => 0 := by
      funext k
      have h1 : ¬ (2 * (k + (m + 1)) < s.length) := by omega
      have h2 : ¬ (2 * (k + (m + 1)) + 1 < s.length) := by omega
      simp [extendBits, h1, h2, digitVal]
    rw [hzero, tsum_zero]
  have hsumLo : rhoLo s = ∑ k ∈ Finset.range (m + 1),
      (digitVal (extendBits s false (2 * k)) (extendBits s false (2 * k + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + 2) := by
    unfold rhoLo rho
    rw [← hsplitLo, htailLo, add_zero]
  have hsame : ∑ k ∈ Finset.range m,
      (digitVal (extendBits s true (2 * k)) (extendBits s true (2 * k + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + 2) =
      ∑ k ∈ Finset.range m,
      (digitVal (extendBits s false (2 * k)) (extendBits s false (2 * k + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (k + 2) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < m := Finset.mem_range.mp hk
    have h1 : 2 * k < s.length := by omega
    have h2 : 2 * k + 1 < s.length := by omega
    simp [extendBits, h1, h2]
  have hdiff : rhoHi s - rhoLo s =
      (if s.length % 2 = 0 then (4 : ℝ) else 3) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [hrho, hsumLo, Finset.sum_range_succ, Finset.sum_range_succ, hsame]
    have h2 : ¬ (2 * m + 1 < s.length) := by omega
    by_cases heven : s.length % 2 = 0
    · have h1 : ¬ (2 * m < s.length) := by omega
      simp only [heven, ↓reduceIte, extendBits, h1, h2, ↓reduceDIte, digitVal,
        Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd, add_zero, Nat.cast_ofNat, Nat.cast_zero,
        zero_mul]
      ring
    · have h1 : 2 * m < s.length := by omega
      simp only [heven, ↓reduceIte, extendBits, h1, h2, ↓reduceDIte, digitVal,
        Bool.toNat_true, Bool.toNat_false, add_zero, Nat.cast_add, Nat.cast_one]
      ring
  have : rhoHi s = rhoLo s + (if s.length % 2 = 0 then (4 : ℝ) else 3) * (1 / 2 : ℝ) ^ (m + 2) := by
    linarith
  rw [this, hrhoLo]
  simp only [numHi, m, Nat.cast_add]
  split_ifs <;> push_cast <;> ring

lemma rhoLo_le_rhoHi (s : List Bool) : rhoLo s ≤ rhoHi s := by
  refine rho_mono fun j => ?_
  simp only [extendBits]
  split_ifs
  · exact le_rfl
  · decide

lemma rhoHi_sub_rhoLo_le (s : List Bool) :
    rhoHi s - rhoLo s ≤ (1 / 2 : ℝ) ^ (s.length / 2) := by
  rw [rhoLo_eq_numLo, rhoHi_eq_numHi]
  simp only [numHi, Nat.cast_add]
  have hle : ((if s.length % 2 = 0 then 4 else 3 : ℕ) : ℝ) ≤ 4 := by
    split_ifs <;> norm_num
  calc ((numLo s : ℝ) + ((if s.length % 2 = 0 then 4 else 3 : ℕ) : ℝ)) *
          (1 / 2 : ℝ) ^ (s.length / 2 + 2) -
        (numLo s : ℝ) * (1 / 2 : ℝ) ^ (s.length / 2 + 2)
      = ((if s.length % 2 = 0 then 4 else 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s.length / 2 + 2) := by ring
    _ ≤ 4 * (1 / 2 : ℝ) ^ (s.length / 2 + 2) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (1 / 2 : ℝ) ^ (s.length / 2) := by
        rw [pow_add]; ring

lemma rhoLo_nil : rhoLo [] = 0 := by
  rw [rhoLo_eq_numLo]; simp [numLo]

lemma rhoHi_nil : rhoHi [] = 1 := by
  rw [rhoHi_eq_numHi]; simp [numHi, numLo]; norm_num

lemma rhoLo_le_rho_of_prefix (b : ℕ → Bool) (r : ℕ) :
    rhoLo (initialSegment b r) ≤ rho b := by
  refine rho_mono fun j => ?_
  by_cases h : j < r
  · simp [extendBits, initialSegment, h]
  · simp [extendBits, initialSegment, h]

lemma rho_le_rhoHi_of_prefix (b : ℕ → Bool) (r : ℕ) :
    rho b ≤ rhoHi (initialSegment b r) := by
  refine rho_mono fun j => ?_
  by_cases h : j < r
  · simp [extendBits, initialSegment, h]
  · have hlen : ¬ (j < (initialSegment b r).length) := by simp [initialSegment, h]
    simp only [extendBits, dif_neg hlen, Bool.toNat_true]
    exact (by cases b j <;> decide : (b j).toNat ≤ 1)

lemma rhoLo_mono_prefix {s₁ s₂ : List Bool} (h : s₁ <+: s₂) : rhoLo s₁ ≤ rhoLo s₂ := by
  refine rho_mono fun j => ?_
  by_cases h1 : j < s₁.length
  · have h2 : j < s₂.length := lt_of_lt_of_le h1 h.length_le
    simp only [extendBits, dif_pos h1, dif_pos h2]
    rcases h with ⟨t, rfl⟩
    simp [List.getElem_append_left h1]
  · simp only [extendBits, dif_neg h1, Bool.toNat_false]
    exact Nat.zero_le _

lemma rhoHi_anti_prefix {s₁ s₂ : List Bool} (h : s₁ <+: s₂) : rhoHi s₂ ≤ rhoHi s₁ := by
  refine rho_mono fun j => ?_
  by_cases h1 : j < s₁.length
  · have h2 : j < s₂.length := lt_of_lt_of_le h1 h.length_le
    simp only [extendBits, dif_pos h1, dif_pos h2]
    rcases h with ⟨t, rfl⟩
    simp [List.getElem_append_left h1]
  · simp only [extendBits, dif_neg h1, Bool.toNat_true]
    have hle1 : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
    exact hle1 _

lemma extendBits_append_false (s : List Bool) :
    extendBits (s ++ [false]) false = extendBits s false := by
  funext j
  simp only [extendBits, List.length_append, List.length_singleton]
  by_cases h1 : j < s.length
  · have h2 : j < s.length + 1 := by omega
    simp [h1, h2, List.getElem_append_left h1]
  · by_cases h2 : j < s.length + 1
    · have hj : j = s.length := by omega
      subst hj
      simp [h2]
    · simp [h1, h2]

lemma extendBits_append_true (s : List Bool) :
    extendBits (s ++ [true]) true = extendBits s true := by
  funext j
  simp only [extendBits, List.length_append, List.length_singleton]
  by_cases h1 : j < s.length
  · have h2 : j < s.length + 1 := by omega
    simp [h1, h2, List.getElem_append_left h1]
  · by_cases h2 : j < s.length + 1
    · have hj : j = s.length := by omega
      subst hj
      simp [h2]
    · simp [h1, h2]

lemma rhoLo_append_false (s : List Bool) : rhoLo (s ++ [false]) = rhoLo s := by
  simp only [rhoLo, extendBits_append_false]

lemma rhoHi_append_true (s : List Bool) : rhoHi (s ++ [true]) = rhoHi s := by
  simp only [rhoHi, extendBits_append_true]

lemma rhoLo_append_true_lt_rhoHi_append_false (s : List Bool) :
    rhoLo (s ++ [true]) < rhoHi (s ++ [false]) := by
  have hlo : rhoLo (s ++ [true]) = rhoLo s + (1 / 2 : ℝ) ^ (s.length / 2 + 2) := by
    have h1 := rhoLo_eq_numLo (s ++ [true])
    have h2 := rhoLo_eq_numLo s
    let m := s.length / 2
    by_cases heven : s.length % 2 = 0
    · have hlen : (s ++ [true]).length = 2 * m + 1 := by simp [m]; omega
      have hdiv : (s ++ [true]).length / 2 = m := by omega
      have hmod : (s ++ [true]).length % 2 = 1 := by omega
      have hnum : numLo (s ++ [true]) = numLo s + 1 := by
        simp only [numLo, hdiv, hmod, ↓reduceIte]
        rw [if_neg (show ¬ (s.length % 2 = 1) by omega), add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hklt : k < m := Finset.mem_range.mp hk
          have ha : 2 * k < s.length := by omega
          have hb : 2 * k + 1 < s.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ha, List.getElem?_append_left hb, m]
        · have hidx : (s ++ [true]).length - 1 = s.length := by simp
          rw [hidx]
          simp [List.getD_eq_getElem?_getD]
      rw [h1, hdiv, hnum, Nat.cast_add, Nat.cast_one, add_mul, one_mul, h2]
    · have hodd : s.length % 2 = 1 := by omega
      have hlen : (s ++ [true]).length = 2 * (m + 1) := by simp [m]; omega
      have hdiv : (s ++ [true]).length / 2 = m + 1 := by omega
      have hmod : ¬ ((s ++ [true]).length % 2 = 1) := by omega
      have hnum : numLo (s ++ [true]) = 2 * (numLo s + 1) := by
        simp only [numLo, hdiv, hmod, ↓reduceIte, add_zero, hodd]
        rw [Finset.sum_range_succ]
        have hsum_eq : (∑ k ∈ Finset.range m,
            digitVal ((s ++ [true]).getD (2 * k) false) ((s ++ [true]).getD (2 * k + 1) false) *
              2 ^ (m + 1 - k)) =
            2 * ∑ k ∈ Finset.range m,
              digitVal (s.getD (2 * k) false) (s.getD (2 * k + 1) false) * 2 ^ (m - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hklt : k < m := Finset.mem_range.mp hk
          have ha : 2 * k < s.length := by omega
          have hb : 2 * k + 1 < s.length := by omega
          have hexp : m + 1 - k = (m - k) + 1 := by omega
          rw [hexp, pow_succ]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha,
            List.getElem?_append_left hb]
          ring
        have hlast_eq : digitVal ((s ++ [true]).getD (2 * m) false)
            ((s ++ [true]).getD (2 * m + 1) false) * 2 ^ (m + 1 - m) =
            2 * ((s.getD (s.length - 1) false).toNat + 1) := by
          have ha : 2 * m < s.length := by omega
          have heq1 : 2 * m = s.length - 1 := by omega
          have heq2 : 2 * m + 1 = s.length := by omega
          rw [heq2]
          have hg1 : (s ++ [true]).getD (2 * m) false = s.getD (s.length - 1) false := by
            rw [heq1]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (show s.length - 1 < s.length by omega)]
          have hg2 : (s ++ [true]).getD s.length false = true := by
            simp [List.getD_eq_getElem?_getD]
          rw [hg1, hg2, show m + 1 - m = 1 by omega]
          simp [digitVal]
          ring
        rw [hsum_eq, hlast_eq]
        ring
      rw [h1, hdiv, hnum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, h2]
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
      ring
  have hhi : rhoHi (s ++ [false]) = rhoLo s +
      (if s.length % 2 = 0 then (3 : ℝ) else 2) * (1 / 2 : ℝ) ^ (s.length / 2 + 2) := by
    have h1 := rhoHi_eq_numHi (s ++ [false])
    have h2 := rhoLo_eq_numLo (s ++ [false])
    have h3 : rhoLo (s ++ [false]) = rhoLo s := rhoLo_append_false s
    have hsub : rhoHi (s ++ [false]) = rhoLo s +
        ((if (s ++ [false]).length % 2 = 0 then 4 else 3 : ℕ) : ℝ) *
          (1 / 2 : ℝ) ^ ((s ++ [false]).length / 2 + 2) := by
      rw [h1, ← h3, h2]
      simp only [numHi, Nat.cast_add]
      ring
    rw [hsub]
    by_cases heven : s.length % 2 = 0
    · have hdiv : (s ++ [false]).length / 2 = s.length / 2 := by simp; omega
      have hmod : ¬ ((s ++ [false]).length % 2 = 0) := by simp; omega
      simp only [heven, hdiv, hmod, ↓reduceIte, Nat.cast_ofNat]
    · have hdiv : (s ++ [false]).length / 2 = s.length / 2 + 1 := by simp; omega
      have hmod : (s ++ [false]).length % 2 = 0 := by simp; omega
      simp only [heven, hdiv, hmod, ↓reduceIte, Nat.cast_ofNat]
      rw [show s.length / 2 + 1 + 2 = (s.length / 2 + 2) + 1 by omega, pow_succ]
      ring
  rw [hlo, hhi]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (s.length / 2 + 2) := by positivity
  split_ifs <;> linarith

/-! ### 3. Relative interior and child-extension lemma -/

def InRelInt (s : List Bool) (r : ℝ) : Prop :=
  (rhoLo s < r ∨ (rhoLo s = 0 ∧ r = 0)) ∧
  (r < rhoHi s ∨ (rhoHi s = 1 ∧ r = 1))

lemma inRelInt_nil {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : InRelInt [] r := by
  refine ⟨?_, ?_⟩
  · rw [rhoLo_nil]
    rcases eq_or_lt_of_le h0 with rfl | hlt
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl hlt
  · rw [rhoHi_nil]
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl hlt

lemma inRelInt_le {s : List Bool} {r : ℝ} (h : InRelInt s r) :
    rhoLo s ≤ r ∧ r ≤ rhoHi s := by
  constructor
  · rcases h.1 with hlt | ⟨h1, h2⟩
    · exact hlt.le
    · rw [h1, h2]
  · rcases h.2 with hlt | ⟨h1, h2⟩
    · exact hlt.le
    · rw [h1, h2]

lemma inRelInt_of_prefix {s₁ s₂ : List Bool} {r : ℝ} (hp : s₁ <+: s₂) (h : InRelInt s₂ r) :
    InRelInt s₁ r := by
  have hlo := rhoLo_mono_prefix hp
  have hhi := rhoHi_anti_prefix hp
  have hlo0 : 0 ≤ rhoLo s₁ := rho_nonneg _
  have hhi1 : rhoHi s₁ ≤ 1 := rho_le_one _
  constructor
  · rcases h.1 with hlt | ⟨h1, h2⟩
    · exact Or.inl (lt_of_le_of_lt hlo hlt)
    · exact Or.inr ⟨by linarith, h2⟩
  · rcases h.2 with hlt | ⟨h1, h2⟩
    · exact Or.inl (lt_of_lt_of_le hlt hhi)
    · exact Or.inr ⟨by linarith, h2⟩

lemma exists_child_inRelInt {s : List Bool} {r : ℝ} (h : InRelInt s r) :
    ∃ b : Bool, InRelInt (s ++ [b]) r := by
  have hgap := rhoLo_append_true_lt_rhoHi_append_false s
  by_cases hlt : r < rhoHi (s ++ [false])
  · refine ⟨false, ?_, Or.inl hlt⟩
    rw [rhoLo_append_false]
    exact h.1
  · push Not at hlt
    refine ⟨true, Or.inl (lt_of_lt_of_le hgap hlt), ?_⟩
    rw [rhoHi_append_true]
    exact h.2

lemma isOpen_inRelInt (s : List Bool) :
    IsOpen {y : Set.Icc (0 : ℝ) 1 | InRelInt s (y : ℝ)} := by
  have h1 : IsOpen {y : Set.Icc (0 : ℝ) 1 | rhoLo s < (y : ℝ) ∨ (rhoLo s = 0 ∧ (y : ℝ) = 0)} := by
    by_cases h0 : rhoLo s = 0
    · have huniv : {y : Set.Icc (0 : ℝ) 1 | rhoLo s < (y : ℝ) ∨ (rhoLo s = 0 ∧ (y : ℝ) = 0)} =
          Set.univ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, h0, true_and]
        rcases eq_or_lt_of_le y.property.1 with h | h
        · exact Or.inr h.symm
        · exact Or.inl h
      rw [huniv]; exact isOpen_univ
    · have heq : {y : Set.Icc (0 : ℝ) 1 | rhoLo s < (y : ℝ) ∨ (rhoLo s = 0 ∧ (y : ℝ) = 0)} =
          (Subtype.val ⁻¹' Set.Ioi (rhoLo s)) := by
        ext y; simp [h0]
      rw [heq]; exact isOpen_Ioi.preimage continuous_subtype_val
  have h2 : IsOpen {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < rhoHi s ∨ (rhoHi s = 1 ∧ (y : ℝ) = 1)} := by
    by_cases h1' : rhoHi s = 1
    · have huniv : {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < rhoHi s ∨ (rhoHi s = 1 ∧ (y : ℝ) = 1)} =
          Set.univ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, h1', true_and]
        rcases eq_or_lt_of_le y.property.2 with h | h
        · exact Or.inr h
        · exact Or.inl h
      rw [huniv]; exact isOpen_univ
    · have heq : {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < rhoHi s ∨ (rhoHi s = 1 ∧ (y : ℝ) = 1)} =
          (Subtype.val ⁻¹' Set.Iio (rhoHi s)) := by
        ext y; simp [h1']
      rw [heq]; exact isOpen_Iio.preimage continuous_subtype_val
  exact h1.inter h2

lemma exists_ext_inRelInt (s : List Bool) {r : ℝ} (h : InRelInt s r) :
    ∃ b : ℕ → Bool, initialSegment b s.length = s ∧
      (∀ k, InRelInt (initialSegment b k) r) ∧ rho b = r := by
  classical
  let step : {t : List Bool // InRelInt t r} → {t : List Bool // InRelInt t r} :=
    fun ⟨t, ht⟩ =>
      let b := Classical.choose (exists_child_inRelInt ht)
      ⟨t ++ [b], Classical.choose_spec (exists_child_inRelInt ht)⟩
  let seq : ℕ → {t : List Bool // InRelInt t r} :=
    fun n => Nat.rec ⟨s, h⟩ (fun _ prev => step prev) n
  have hlen : ∀ n, (seq n).1.length = s.length + n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih => simp [seq, step, ih]; omega
  have hpref : ∀ n, (seq n).1 <+: (seq (n + 1)).1 := by
    intro n
    exact ⟨[Classical.choose (exists_child_inRelInt (seq n).2)], rfl⟩
  have hpref_le : ∀ {m n}, m ≤ n → (seq m).1 <+: (seq n).1 := by
    intro m n hle
    induction hle with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (hpref _)
  let b : ℕ → Bool := fun j => (seq (j + 1)).1[j]'(by have := hlen (j + 1); omega)
  have hinit_seq : ∀ n, initialSegment b (s.length + n) = (seq n).1 := by
    intro n
    apply List.ext_getElem
    · simp [initialSegment, hlen]
    · intro j hj1 hj2
      simp only [initialSegment, List.getElem_ofFn, b]
      have hjlt : j < s.length + n := by simpa [initialSegment] using hj1
      by_cases hjn : j + 1 ≤ n
      · rcases hpref_le hjn with ⟨t, ht⟩
        have hj' : j < (seq (j + 1)).1.length := by have := hlen (j + 1); omega
        have hget := List.getElem_append_left hj' (bs := t) (h' := by rw [ht]; exact hj2)
        simpa [ht] using hget.symm
      · have hnj : n ≤ j + 1 := by omega
        rcases hpref_le hnj with ⟨t, ht⟩
        have hj' : j < (seq (j + 1)).1.length := by have := hlen (j + 1); omega
        have hget := List.getElem_append_left hj2 (bs := t) (h' := by rw [ht]; exact hj')
        simpa [ht] using hget
  have hinit_s : initialSegment b s.length = s := by
    have h0 := hinit_seq 0
    simpa [seq] using h0
  have hall : ∀ k, InRelInt (initialSegment b k) r := by
    intro k
    have hpk : initialSegment b k <+: initialSegment b (s.length + k) := by
      refine ⟨List.ofFn (fun i : Fin s.length => b (k + i.val)), ?_⟩
      apply List.ext_getElem
      · simp [initialSegment]; omega
      · intro j hj1 hj2
        simp only [initialSegment, List.getElem_ofFn]
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by simp; exact hjk)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp [show k + (j - k) = j by omega]
    rw [hinit_seq k] at hpk
    exact inRelInt_of_prefix hpk (seq k).2
  have hrho : rho b = r := by
    by_contra hne
    have hpos : 0 < |rho b - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hlim |rho b - r| hpos).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
    have hsand1 := rhoLo_le_rho_of_prefix b (2 * m)
    have hsand2 := rho_le_rhoHi_of_prefix b (2 * m)
    have hsand3 := inRelInt_le (hall (2 * m))
    have hwidth := rhoHi_sub_rhoLo_le (initialSegment b (2 * m))
    have hdiv : (initialSegment b (2 * m)).length / 2 = m := by simp [initialSegment]
    rw [hdiv] at hwidth
    have habs : |rho b - r| ≤ (1 / 2 : ℝ) ^ m := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact ⟨b, hinit_s, hall, hrho⟩

/-! ### 4. Hilbert-cube columns, closed set `S_x`, interior `S_x_int`, and Baire category -/

lemma nat_pair_strictMono_right (n : ℕ) : StrictMono (Nat.pair n) := by
  intro a b hab
  simp only [Nat.pair]
  split_ifs with h1 h2 h2
  · nlinarith
  · omega
  · have hsq : n * n + n + a < (n + 1) * (n + 1) := by nlinarith
    have hsq2 : (n + 1) * (n + 1) ≤ b * b := by nlinarith
    omega
  · omega

def col (p : ℕ → Bool) (n : ℕ) : ℕ → Bool :=
  fun j => p (Nat.pair n j)

def colLen (L n : ℕ) : ℕ :=
  (List.range L).countP (fun j => decide (Nat.pair n j < L))

lemma lt_colLen_iff (L n j : ℕ) : j < colLen L n ↔ Nat.pair n j < L := by
  have hmono : ∀ a b, a ≤ b → Nat.pair n b < L → Nat.pair n a < L := by
    intro a b hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb
    · exact lt_trans (nat_pair_strictMono_right n hlt) hb
  have hle_self : ∀ k, k ≤ Nat.pair n k := fun k => Nat.right_le_pair n k
  have hcount : ∀ m : ℕ, (List.range m).countP (fun j => decide (Nat.pair n j < L)) =
      if h : ∃ k < m, ¬ (Nat.pair n k < L) then
        Nat.find h
      else m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
        by_cases h1 : ∃ k < m, ¬ (Nat.pair n k < L)
        · have h2 : ∃ k < m + 1, ¬ (Nat.pair n k < L) := by
            rcases h1 with ⟨k, hk, hnk⟩; exact ⟨k, Nat.lt_succ_of_lt hk, hnk⟩
          have hnm : ¬ (Nat.pair n m < L) := by
            rcases h1 with ⟨k, hk, hnk⟩
            intro hm; exact hnk (hmono k m (le_of_lt hk) hm)
          rw [dif_pos h1, dif_pos h2]
          simp only [decide_eq_false_iff_not.mpr hnm, Bool.false_eq_true, ↓reduceIte, add_zero]
          apply le_antisymm
          · exact Nat.find_min' h1 (by
              have hspec := Nat.find_spec h2
              have hle : Nat.find h2 ≤ Nat.find h1 :=
                Nat.find_min' h2 ⟨Nat.lt_succ_of_lt (Nat.find_spec h1).1, (Nat.find_spec h1).2⟩
              exact ⟨lt_of_le_of_lt hle (Nat.find_spec h1).1, hspec.2⟩)
          · exact Nat.find_min' h2 ⟨Nat.lt_succ_of_lt (Nat.find_spec h1).1, (Nat.find_spec h1).2⟩
        · rw [dif_neg h1]
          by_cases hm : Nat.pair n m < L
          · have h2 : ¬ ∃ k < m + 1, ¬ (Nat.pair n k < L) := by
              rintro ⟨k, hk, hnk⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · exact h1 ⟨k, hlt, hnk⟩
              · exact hnk hm
            rw [dif_neg h2]
            simp [hm]
          · have h2 : ∃ k < m + 1, ¬ (Nat.pair n k < L) := ⟨m, Nat.lt_succ_self m, hm⟩
            rw [dif_pos h2]
            simp only [decide_eq_false_iff_not.mpr hm, Bool.false_eq_true, ↓reduceIte, add_zero]
            symm
            apply le_antisymm
            · exact Nat.find_min' h2 ⟨Nat.lt_succ_self m, hm⟩
            · by_contra hlt
              have hlt' : Nat.find h2 < m := Nat.lt_of_not_le hlt
              exact h1 ⟨Nat.find h2, hlt', (Nat.find_spec h2).2⟩
  rw [colLen, hcount L]
  by_cases h : ∃ k < L, ¬ (Nat.pair n k < L)
  · rw [dif_pos h]
    constructor
    · intro hj
      by_contra hnot
      exact absurd (Nat.find_min' h ⟨lt_trans hj (Nat.find_spec h).1, hnot⟩) (not_le_of_gt hj)
    · intro hj
      by_contra hge
      have hge' : Nat.find h ≤ j := Nat.le_of_not_lt hge
      exact (Nat.find_spec h).2 (hmono _ _ hge' hj)
  · rw [dif_neg h]
    constructor
    · intro hj
      by_contra hnot
      exact h ⟨j, hj, hnot⟩
    · intro hj
      exact lt_of_le_of_lt (hle_self j) hj

lemma colLen_zero_of_ge {L n : ℕ} (h : L ≤ n) : colLen L n = 0 := by
  by_contra hne
  have hpos : 0 < colLen L n := Nat.pos_of_ne_zero hne
  have hlt := (lt_colLen_iff L n 0).mp hpos
  have hle : n ≤ Nat.pair n 0 := Nat.left_le_pair n 0
  omega

def colPrefix (τ : List Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun j : Fin (colLen τ.length n) => τ.getD (Nat.pair n j.val) false)

lemma colPrefix_length (τ : List Bool) (n : ℕ) :
    (colPrefix τ n).length = colLen τ.length n := by
  simp [colPrefix]

lemma colPrefix_nil_of_ge {τ : List Bool} {n : ℕ} (h : τ.length ≤ n) :
    colPrefix τ n = [] := by
  rw [List.eq_nil_iff_length_eq_zero, colPrefix_length]
  exact colLen_zero_of_ge h

lemma colPrefix_initialSegment (p : ℕ → Bool) (L n : ℕ) :
    colPrefix (initialSegment p L) n = initialSegment (col p n) (colLen L n) := by
  apply List.ext_getElem
  · simp [colPrefix, initialSegment]
  · intro j hj1 hj2
    have hjlt : j < colLen L n := by simpa [colPrefix, initialSegment] using hj1
    have hpair : Nat.pair n j < L := (lt_colLen_iff L n j).mp hjlt
    simp only [colPrefix, initialSegment, List.getElem_ofFn, col,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hpair, ↓reduceDIte, Option.getD_some]

lemma colPrefix_isPrefix_of_isPrefix {τ₁ τ₂ : List Bool} (h : τ₁ <+: τ₂) (n : ℕ) :
    colPrefix τ₁ n <+: colPrefix τ₂ n := by
  have hlen : colLen τ₁.length n ≤ colLen τ₂.length n := by
    by_contra hgt
    push Not at hgt
    have h1 : Nat.pair n (colLen τ₂.length n) < τ₁.length := (lt_colLen_iff _ _ _).mp hgt
    have h2 : Nat.pair n (colLen τ₂.length n) < τ₂.length := lt_of_lt_of_le h1 h.length_le
    exact lt_irrefl _ ((lt_colLen_iff _ _ _).mpr h2)
  refine ⟨List.ofFn (fun j : Fin (colLen τ₂.length n - colLen τ₁.length n) =>
      τ₂.getD (Nat.pair n (colLen τ₁.length n + j.val)) false), ?_⟩
  apply List.ext_getElem
  · simp [colPrefix]; omega
  · intro j hj1 hj2
    simp only [colPrefix, List.getElem_ofFn]
    by_cases hlt : j < colLen τ₁.length n
    · rw [List.getElem_append_left (by simp; exact hlt)]
      simp only [List.getElem_ofFn]
      have hp : Nat.pair n j < τ₁.length := (lt_colLen_iff _ _ _).mp hlt
      rcases h with ⟨t, rfl⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hp]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      have hsub : colLen τ₁.length n + (j - colLen τ₁.length n) = j := by omega
      rw [hsub]

def S_x (x : HilbertCube) : Set (ℕ → Bool) :=
  {p | ∀ n, rho (col p n) = (x n : ℝ)}

theorem isClosed_S_x (x : HilbertCube) : IsClosed (S_x x) := by
  have heq : S_x x = ⋂ n : ℕ, {p : ℕ → Bool | rho (col p n) = (x n : ℝ)} := by
    ext p; simp [S_x]
  rw [heq]
  refine isClosed_iInter fun n => ?_
  have hcol_cont : Continuous (fun p : ℕ → Bool => col p n) :=
    continuous_pi fun j => continuous_apply (Nat.pair n j)
  exact isClosed_singleton.preimage (continuous_rho.comp hcol_cont)

def S_x_int (x : HilbertCube) : Set (ℕ → Bool) :=
  {p | p ∈ S_x x ∧ ∀ L n, InRelInt (colPrefix (initialSegment p L) n) (x n : ℝ)}

def cylOpen (τ : List Bool) : Set HilbertCube :=
  {y | ∀ n, InRelInt (colPrefix τ n) (y n : ℝ)}

lemma isOpen_cylOpen (τ : List Bool) : IsOpen (cylOpen τ) := by
  have heq : cylOpen τ =
      ⋂ n : Fin τ.length, (fun y : HilbertCube => y n.val) ⁻¹'
        {r : Set.Icc (0 : ℝ) 1 | InRelInt (colPrefix τ n.val) (r : ℝ)} := by
    ext y
    simp only [cylOpen, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h n; exact h n.val
    · intro h n
      by_cases hn : n < τ.length
      · exact h ⟨n, hn⟩
      · rw [colPrefix_nil_of_ge (by omega)]
        exact inRelInt_nil (y n).property.1 (y n).property.2
  rw [heq]
  exact isOpen_iInter_of_finite fun n => (isOpen_inRelInt _).preimage (continuous_apply n.val)

theorem mem_cylOpen_iff (x : HilbertCube) (τ : List Bool) :
    x ∈ cylOpen τ ↔ ∃ p ∈ S_x_int x, initialSegment p τ.length = τ := by
  constructor
  · intro hx
    have hchoose : ∀ n : ℕ, ∃ b : ℕ → Bool,
        initialSegment b (colPrefix τ n).length = colPrefix τ n ∧
        (∀ k, InRelInt (initialSegment b k) (x n : ℝ)) ∧ rho b = (x n : ℝ) :=
      fun n => exists_ext_inRelInt (colPrefix τ n) (hx n)
    choose b hb_init hb_int hb_rho using hchoose
    let p : ℕ → Bool := fun i => b (Nat.unpair i).1 (Nat.unpair i).2
    have hcol : ∀ n, col p n = b n := by
      intro n; funext j; simp [col, p, Nat.unpair_pair]
    have hpS : p ∈ S_x x := fun n => by rw [hcol n]; exact hb_rho n
    have hpInt : p ∈ S_x_int x := by
      refine ⟨hpS, fun L n => ?_⟩
      rw [colPrefix_initialSegment, hcol n]
      exact hb_int n (colLen L n)
    have hpInit : initialSegment p τ.length = τ := by
      apply List.ext_getElem
      · simp [initialSegment]
      · intro i hi1 hi2
        have hilt : i < τ.length := by simpa [initialSegment] using hi1
        rcases hu : Nat.unpair i with ⟨n, j⟩
        have hpair : Nat.pair n j = i := by
          have := Nat.pair_unpair i
          rw [hu] at this
          exact this
        have hjlt : j < colLen τ.length n := (lt_colLen_iff τ.length n j).mpr (hpair ▸ hilt)
        have hget := congrArg (fun l : List Bool => l.getD j false) (hb_init n)
        have hl1 : (initialSegment (b n) (colPrefix τ n).length).getD j false = b n j := by
          have hj' : j < (colPrefix τ n).length := by rw [colPrefix_length]; exact hjlt
          simp [initialSegment, List.getD_eq_getElem?_getD, hj']
        have hl2 : (colPrefix τ n).getD j false = τ[i]'hi2 := by
          simp only [colPrefix, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjlt, ↓reduceDIte,
            Option.getD_some, hpair, List.getElem?_eq_getElem hi2]
        rw [hl1, hl2] at hget
        simp [initialSegment, p, hu, hget]
    exact ⟨p, hpInt, hpInit⟩
  · rintro ⟨p, hp, hinit⟩ n
    have := hp.2 τ.length n
    rwa [hinit] at this

lemma S_x_int_nonempty (x : HilbertCube) : (S_x_int x).Nonempty := by
  have hnil : x ∈ cylOpen [] := by
    intro n
    rw [colPrefix_nil_of_ge (Nat.zero_le n)]
    exact inRelInt_nil (x n).property.1 (x n).property.2
  obtain ⟨p, hp, _⟩ := (mem_cylOpen_iff x []).mp hnil
  exact ⟨p, hp⟩

/-- Direct Baire category theorem on `S_x_int x`: if `S_x_int x` is covered by countably many
sets `E e`, some `E e` is dense in `[σ] ∩ S_x_int x` for some nonempty cylinder `[σ]`. -/
theorem baire_S_x_int {x : HilbertCube} {ι : Type*} [Countable ι]
    (E : ι → Set (ℕ → Bool)) (hcov : S_x_int x ⊆ ⋃ i, E i) :
    ∃ (i : ι) (σ : List Bool),
      (∃ p ∈ S_x_int x, initialSegment p σ.length = σ) ∧
      ∀ τ : List Bool, σ <+: τ →
        (∃ p ∈ S_x_int x, initialSegment p τ.length = τ) →
        ∃ p ∈ S_x_int x, initialSegment p τ.length = τ ∧ p ∈ E i := by
  classical
  by_contra hnot
  push Not at hnot
  -- Handle empty index type
  by_cases hne_ι : Nonempty ι
  · obtain ⟨enum, henum⟩ := exists_surjective_nat ι
    have hstep : ∀ (n : ℕ) (σ : List Bool),
        (∃ p ∈ S_x_int x, initialSegment p σ.length = σ) →
        ∃ τ : List Bool, σ <+: τ ∧ σ.length < τ.length ∧
          (∃ p ∈ S_x_int x, initialSegment p τ.length = τ) ∧
          ∀ p ∈ S_x_int x, initialSegment p τ.length = τ → p ∉ E (enum n) := by
      intro n σ hσ
      obtain ⟨p₀, hp₀, hp₀_init⟩ := hσ
      let σ' := initialSegment p₀ (σ.length + 1)
      have hσ_pref : σ <+: σ' := by
        refine ⟨[p₀ σ.length], ?_⟩
        apply List.ext_getElem
        · simp [σ', initialSegment]
        · intro j hj1 hj2
          simp only [σ', initialSegment, List.getElem_ofFn]
          by_cases hjl : j < σ.length
          · rw [List.getElem_append_left hjl]
            have := congrArg (fun l : List Bool => l.getD j false) hp₀_init
            simpa [initialSegment, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjl,
              List.getElem?_eq_getElem hjl] using this.symm
          · have hjeq : j = σ.length := by simp [σ', initialSegment] at hj2; omega
            subst hjeq
            rw [List.getElem_append_right le_rfl]
            simp
      have hσ'_ne : ∃ p ∈ S_x_int x, initialSegment p σ'.length = σ' :=
        ⟨p₀, hp₀, by
          have hlen : σ'.length = σ.length + 1 := by simp [σ', initialSegment]
          rw [hlen]⟩
      obtain ⟨τ, hpref', hτ_ne, hτ_miss⟩ := hnot (enum n) σ' hσ'_ne
      refine ⟨τ, hσ_pref.trans hpref', ?_, hτ_ne, hτ_miss⟩
      have hlen1 : σ.length < σ'.length := by simp [σ', initialSegment]
      exact lt_of_lt_of_le hlen1 hpref'.length_le
    let State := {σ : List Bool // ∃ p ∈ S_x_int x, initialSegment p σ.length = σ}
    obtain ⟨p_init, hp_init⟩ := S_x_int_nonempty x
    let s₀ : State := ⟨[], ⟨p_init, hp_init, rfl⟩⟩
    let nextState : ℕ → State → State := fun n s =>
      ⟨Classical.choose (hstep n s.1 s.2), (Classical.choose_spec (hstep n s.1 s.2)).2.2.1⟩
    let seq : ℕ → State := fun n => Nat.rec s₀ (fun k prev => nextState k prev) n
    have hpref_step : ∀ n, (seq n).1 <+: (seq (n + 1)).1 :=
      fun n => (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).1
    have hlen_step : ∀ n, (seq n).1.length < (seq (n + 1)).1.length :=
      fun n => (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.1
    have hmiss_step : ∀ n, ∀ p ∈ S_x_int x, initialSegment p (seq (n + 1)).1.length = (seq (n + 1)).1 →
        p ∉ E (enum n) :=
      fun n => (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2.2
    have hlen_ge : ∀ n, n ≤ (seq n).1.length := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => have := hlen_step n; omega
    have hpref_le : ∀ {m n}, m ≤ n → (seq m).1 <+: (seq n).1 := by
      intro m n hle
      induction hle with
      | refl => exact List.prefix_rfl
      | step _ ih => exact ih.trans (hpref_step _)
    let p : ℕ → Bool := fun j => (seq (j + 1)).1[j]'(by have := hlen_ge (j + 1); omega)
    have hinit_seq : ∀ n, initialSegment p (seq n).1.length = (seq n).1 := by
      intro n
      apply List.ext_getElem
      · simp [initialSegment]
      · intro j hj1 hj2
        simp only [initialSegment, List.getElem_ofFn, p]
        by_cases hjn : j + 1 ≤ n
        · rcases hpref_le hjn with ⟨t, ht⟩
          have hj' : j < (seq (j + 1)).1.length := by have := hlen_ge (j + 1); omega
          have hget := List.getElem_append_left hj' (bs := t) (h' := by rw [ht]; exact hj2)
          simpa [ht] using hget.symm
        · have hnj : n ≤ j + 1 := by omega
          rcases hpref_le hnj with ⟨t, ht⟩
          have hj' : j < (seq (j + 1)).1.length := by have := hlen_ge (j + 1); omega
          have hget := List.getElem_append_left hj2 (bs := t) (h' := by rw [ht]; exact hj')
          simpa [ht] using hget
    have hp_int_all : ∀ L n, InRelInt (colPrefix (initialSegment p L) n) (x n : ℝ) := by
      intro L n
      have hLle : L ≤ (seq L).1.length := hlen_ge L
      obtain ⟨q, hq, hq_init⟩ := (seq L).2
      have heq_seg : initialSegment p L = initialSegment q L := by
        apply List.ext_getElem
        · simp [initialSegment]
        · intro j hj1 hj2
          have hjL : j < L := by simpa [initialSegment] using hj1
          have hjp : j < (seq L).1.length := lt_of_lt_of_le hjL hLle
          have h1 := congrArg (fun l : List Bool => l.getD j false) (hinit_seq L)
          have h2 := congrArg (fun l : List Bool => l.getD j false) hq_init
          have h1' : p j = (seq L).1.getD j false := by
            simpa [initialSegment, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjp] using h1
          have h2' : q j = (seq L).1.getD j false := by
            simpa [initialSegment, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjp] using h2
          simp [initialSegment, h1', h2']
      rw [heq_seg]
      exact hq.2 L n
    have hpS : p ∈ S_x x := by
      intro n
      by_contra hne
      have hpos : 0 < |rho (col p n) - (x n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hlim |rho (col p n) - (x n : ℝ)| hpos).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
      let L := Nat.pair n (2 * m) + 1
      have hcl : 2 * m < colLen L n := (lt_colLen_iff L n (2 * m)).mpr (Nat.lt_succ_self _)
      have hrel := hp_int_all L n
      rw [colPrefix_initialSegment] at hrel
      have hsand1 := rhoLo_le_rho_of_prefix (col p n) (colLen L n)
      have hsand2 := rho_le_rhoHi_of_prefix (col p n) (colLen L n)
      have hsand3 := inRelInt_le hrel
      have hwidth := rhoHi_sub_rhoLo_le (initialSegment (col p n) (colLen L n))
      have hdiv : m ≤ (initialSegment (col p n) (colLen L n)).length / 2 := by
        simp [initialSegment]; omega
      have hpow : (1 / 2 : ℝ) ^ ((initialSegment (col p n) (colLen L n)).length / 2) ≤
          (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv
      have habs : |rho (col p n) - (x n : ℝ)| ≤ (1 / 2 : ℝ) ^ m :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hp_mem : p ∈ S_x_int x := ⟨hpS, hp_int_all⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hp_mem)
    obtain ⟨n, rfl⟩ := henum i
    exact hmiss_step n p hp_mem (hinit_seq (n + 1)) hi
  · obtain ⟨p, hp⟩ := S_x_int_nonempty x
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hcov hp)
    exact hne_ι ⟨i⟩

end

end MO336034.SignedDigit

/-! ===== MO336034/PrePointable.lean ===== -/

namespace MO336034.PrePointable

open OMA.S_mo_336034 MO336034.PoincareMiranda MO336034.SignedDigit Filter Topology

/-! ### 1. Exact integer compatibility predicate for two finite strings -/

def compatCols (σ τ : List Bool) : Bool :=
  (List.range σ.length).foldl
    (fun acc n =>
      acc && decide (numLo (colPrefix σ n) ≤ numHi (colPrefix τ n) ∧
                     numLo (colPrefix τ n) ≤ numHi (colPrefix σ n)))
    true

lemma foldl_and_true {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x => acc && f x) init = true ↔ init = true ∧ ∀ x ∈ l, f x = true := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto

lemma compatCols_eq_true_iff (σ τ : List Bool) :
    compatCols σ τ = true ↔
      ∀ n < σ.length,
        numLo (colPrefix σ n) ≤ numHi (colPrefix τ n) ∧
        numLo (colPrefix τ n) ≤ numHi (colPrefix σ n) := by
  simp [compatCols, foldl_and_true, List.mem_range]

lemma numLo_le_numHi_iff_rhoLo_le_rhoHi {s₁ s₂ : List Bool} (hlen : s₁.length = s₂.length) :
    numLo s₁ ≤ numHi s₂ ↔ rhoLo s₁ ≤ rhoHi s₂ := by
  rw [rhoLo_eq_numLo, rhoHi_eq_numHi, hlen]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (s₂.length / 2 + 2) := by positivity
  rw [mul_le_mul_iff_left₀ hpos]
  exact_mod_cast Iff.rfl

def treeOfPath (p : ℕ → Bool) : Set (List Bool) :=
  {σ | compatCols σ (initialSegment p σ.length) = true}

lemma mem_treeOfPath_iff (p : ℕ → Bool) (σ : List Bool) :
    σ ∈ treeOfPath p ↔
      ∀ n < σ.length,
        rhoLo (colPrefix σ n) ≤ rhoHi (colPrefix (initialSegment p σ.length) n) ∧
        rhoLo (colPrefix (initialSegment p σ.length) n) ≤ rhoHi (colPrefix σ n) := by
  change compatCols σ (initialSegment p σ.length) = true ↔ _
  rw [compatCols_eq_true_iff]
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  have hlen : (colPrefix σ n).length = (colPrefix (initialSegment p σ.length) n).length := by
    simp [colPrefix_length, initialSegment]
  rw [numLo_le_numHi_iff_rhoLo_le_rhoHi hlen, numLo_le_numHi_iff_rhoLo_le_rhoHi hlen.symm]

lemma initialSegment_isPrefix_of_le (p : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    initialSegment p m <+: initialSegment p n := by
  refine ⟨List.ofFn (fun i : Fin (n - m) => p (m + i.val)), ?_⟩
  apply List.ext_getElem
  · simp [initialSegment]; omega
  · intro j hj1 hj2
    simp only [initialSegment, List.getElem_ofFn]
    by_cases hjm : j < m
    · rw [List.getElem_append_left (by simp; exact hjm)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp [show m + (j - m) = j by omega]

lemma isTree_treeOfPath (p : ℕ → Bool) : IsTree (treeOfPath p) := by
  intro σ₂ σ₁ h₂ hpref
  rw [mem_treeOfPath_iff] at h₂ ⊢
  intro n hn
  have hn₂ : n < σ₂.length := lt_of_lt_of_le hn hpref.length_le
  obtain ⟨hA, hB⟩ := h₂ n hn₂
  have hp1 : colPrefix σ₁ n <+: colPrefix σ₂ n := colPrefix_isPrefix_of_isPrefix hpref n
  have hp2 : colPrefix (initialSegment p σ₁.length) n <+:
      colPrefix (initialSegment p σ₂.length) n :=
    colPrefix_isPrefix_of_isPrefix (initialSegment_isPrefix_of_le p hpref.length_le) n
  exact ⟨le_trans (rhoLo_mono_prefix hp1) (le_trans hA (rhoHi_anti_prefix hp2)),
         le_trans (rhoLo_mono_prefix hp2) (le_trans hB (rhoHi_anti_prefix hp1))⟩

lemma branches_treeOfPath {x : HilbertCube} {p : ℕ → Bool} (hp : p ∈ S_x x) :
    branches (treeOfPath p) = S_x x := by
  ext q
  simp only [branches, Set.mem_ofPred_eq, mem_treeOfPath_iff, initialSegment, List.length_ofFn]
  constructor
  · intro hq n
    by_contra hne
    have hpos : 0 < |rho (col q n) - (x n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlim : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.const_mul (2 : ℝ)
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hlim |rho (col q n) - (x n : ℝ)| hpos).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
    let L := Nat.pair n (2 * m) + 1
    have hnL : n < L := Nat.lt_succ_of_le (Nat.left_le_pair n (2 * m))
    obtain ⟨hA, hB⟩ := hq L n hnL
    change rhoLo (colPrefix (initialSegment q L) n) ≤
      rhoHi (colPrefix (initialSegment p L) n) at hA
    change rhoLo (colPrefix (initialSegment p L) n) ≤
      rhoHi (colPrefix (initialSegment q L) n) at hB
    rw [colPrefix_initialSegment, colPrefix_initialSegment] at hA hB
    have hq1 := rhoLo_le_rho_of_prefix (col q n) (colLen L n)
    have hq2 := rho_le_rhoHi_of_prefix (col q n) (colLen L n)
    have hp1 := rhoLo_le_rho_of_prefix (col p n) (colLen L n)
    have hp2 := rho_le_rhoHi_of_prefix (col p n) (colLen L n)
    have hpx : rho (col p n) = (x n : ℝ) := hp n
    have hcl : 2 * m < colLen L n := (lt_colLen_iff L n (2 * m)).mpr (Nat.lt_succ_self _)
    have hdiv : m ≤ (initialSegment (col q n) (colLen L n)).length / 2 := by
      simp [initialSegment]; omega
    have hdivp : m ≤ (initialSegment (col p n) (colLen L n)).length / 2 := by
      simp [initialSegment]; omega
    have hwq : rhoHi (initialSegment (col q n) (colLen L n)) -
        rhoLo (initialSegment (col q n) (colLen L n)) ≤ (1 / 2 : ℝ) ^ m :=
      le_trans (rhoHi_sub_rhoLo_le _) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv)
    have hwp : rhoHi (initialSegment (col p n) (colLen L n)) -
        rhoLo (initialSegment (col p n) (colLen L n)) ≤ (1 / 2 : ℝ) ^ m :=
      le_trans (rhoHi_sub_rhoLo_le _) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdivp)
    have habs : |rho (col q n) - (x n : ℝ)| ≤ 2 * (1 / 2 : ℝ) ^ m :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · intro hq L n _
    change rhoLo (colPrefix (initialSegment q L) n) ≤
        rhoHi (colPrefix (initialSegment p L) n) ∧
      rhoLo (colPrefix (initialSegment p L) n) ≤
        rhoHi (colPrefix (initialSegment q L) n)
    rw [colPrefix_initialSegment, colPrefix_initialSegment]
    have hq1 := rhoLo_le_rho_of_prefix (col q n) (colLen L n)
    have hq2 := rho_le_rhoHi_of_prefix (col q n) (colLen L n)
    have hp1 := rhoLo_le_rho_of_prefix (col p n) (colLen L n)
    have hp2 := rho_le_rhoHi_of_prefix (col p n) (colLen L n)
    have hqx : rho (col q n) = (x n : ℝ) := hq n
    have hpx : rho (col p n) = (x n : ℝ) := hp n
    constructor <;> linarith

/-! ### 2. Primitive-recursive oracle computability of `treeOfPath p` -/

private lemma primrec_bool_toNat : Primrec Bool.toNat := by
  have heq : Bool.toNat = fun b => cond b 1 0 := by funext b; cases b <;> rfl
  rw [heq]
  exact Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)

private lemma primrec_decide_lt : Primrec₂ (fun a b : ℕ => decide (a < b)) :=
  Primrec.nat_lt.decide

private lemma primrec_decide_le : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) :=
  Primrec.nat_le.decide

private lemma primrec_decide_eq : Primrec₂ (fun a b : ℕ => decide (a = b)) :=
  Primrec.eq.decide

private lemma primrec_colLen : Primrec₂ colLen := by
  have heq : (fun p : ℕ × ℕ => colLen p.1 p.2) =
      fun p => (List.range p.1).foldl
        (fun acc j => cond (decide (Nat.pair p.2 j < p.1)) (acc + 1) acc) 0 := by
    funext ⟨L, n⟩
    simp only [colLen]
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        l.foldl (fun a j => cond (decide (Nat.pair n j < L)) (a + 1) a) acc =
          acc + l.countP (fun j => decide (Nat.pair n j < L)) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x t ih =>
          intro acc
          simp only [List.foldl_cons, ih, List.countP_cons]
          cases decide (Nat.pair n x < L)
          · simp
          · simp; omega
    simpa using (hfold (List.range L) 0).symm
  show Primrec (fun p : ℕ × ℕ => colLen p.1 p.2)
  rw [heq]
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (aj : ℕ × ℕ) =>
      cond (decide (Nat.pair p.2 aj.2 < p.1)) (aj.1 + 1) aj.1) := by
    have hcond : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        decide (Nat.pair q.1.2 q.2.2 < q.1.1)) :=
      primrec_decide_lt.comp
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
    exact Primrec.cond hcond
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) (Primrec.const 0) hstep

private lemma primrec_colPrefix : Primrec₂ colPrefix := by
  have heq : (fun p : List Bool × ℕ => colPrefix p.1 p.2) =
      fun p => (List.range (colLen p.1.length p.2)).map (fun j => p.1.getD (Nat.pair p.2 j) false) := by
    funext ⟨τ, n⟩
    apply List.ext_getElem
    · simp [colPrefix]
    · intro j hj1 hj2
      simp [colPrefix]
  show Primrec (fun p : List Bool × ℕ => colPrefix p.1 p.2)
  rw [heq]
  refine Primrec.list_map
    (Primrec.list_range.comp (primrec_colLen.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)) ?_
  show Primrec (fun q : (List Bool × ℕ) × ℕ => q.1.1.getD (Nat.pair q.1.2 q.2) false)
  exact (Primrec.list_getD false).comp
    (Primrec.fst.comp Primrec.fst)
    (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma primrec_digitVal : Primrec₂ digitVal :=
  Primrec.nat_add.comp (primrec_bool_toNat.comp Primrec.fst) (primrec_bool_toNat.comp Primrec.snd)

private lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have heq : (fun n : ℕ => 2 ^ n) = Nat.rec (1 : ℕ) (fun _ ih => ih + ih) := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ, ih]; omega
  rw [heq]
  exact Primrec.nat_rec₁ (1 : ℕ) (Primrec.nat_add.comp Primrec.snd Primrec.snd)

private lemma primrec_numLo : Primrec numLo := by
  have hfold_sum : ∀ (m : ℕ) (f : ℕ → ℕ),
      (List.range m).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ Finset.range m, f k := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, ih]
  have heq : numLo = fun s =>
      ((List.range (s.length / 2)).foldl
        (fun acc k => acc + digitVal (s.getD (2 * k) false) (s.getD (2 * k + 1) false) *
          2 ^ (s.length / 2 - k)) 0) +
      cond (decide (s.length % 2 = 1)) (s.getD (s.length - 1) false).toNat 0 := by
    funext s
    simp only [numLo, hfold_sum]
    congr 1
    by_cases h : s.length % 2 = 1 <;> simp [h]
  rw [heq]
  have hdiv2 : Primrec (fun s : List Bool => s.length / 2) :=
    Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)
  have hstep1 : Primrec₂ (fun (s : List Bool) (ak : ℕ × ℕ) =>
      ak.1 + digitVal (s.getD (2 * ak.2) false) (s.getD (2 * ak.2 + 1) false) *
        2 ^ (s.length / 2 - ak.2)) := by
    have hk : Primrec (fun q : List Bool × (ℕ × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
    have hs : Primrec (fun q : List Bool × (ℕ × ℕ) => q.1) := Primrec.fst
    have h2k : Primrec (fun q : List Bool × (ℕ × ℕ) => 2 * q.2.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) hk
    have h2k1 : Primrec (fun q : List Bool × (ℕ × ℕ) => 2 * q.2.2 + 1) :=
      Primrec.succ.comp h2k
    have hd : Primrec (fun q : List Bool × (ℕ × ℕ) =>
        digitVal (q.1.getD (2 * q.2.2) false) (q.1.getD (2 * q.2.2 + 1) false)) :=
      primrec_digitVal.comp
        ((Primrec.list_getD false).comp hs h2k)
        ((Primrec.list_getD false).comp hs h2k1)
    have hpow : Primrec (fun q : List Bool × (ℕ × ℕ) => 2 ^ (q.1.length / 2 - q.2.2)) :=
      primrec_pow2.comp (Primrec.nat_sub.comp (hdiv2.comp hs) hk)
    exact Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp hd hpow)
  have hpart1 : Primrec (fun s : List Bool =>
      (List.range (s.length / 2)).foldl
        (fun acc k => acc + digitVal (s.getD (2 * k) false) (s.getD (2 * k + 1) false) *
          2 ^ (s.length / 2 - k)) 0) :=
    Primrec.list_foldl (Primrec.list_range.comp hdiv2) (Primrec.const 0) hstep1
  have hpart2 : Primrec (fun s : List Bool =>
      cond (decide (s.length % 2 = 1)) (s.getD (s.length - 1) false).toNat 0) := by
    refine Primrec.cond
      (primrec_decide_eq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
        (Primrec.const 1))
      (primrec_bool_toNat.comp
        ((Primrec.list_getD false).comp Primrec.id
          (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))))
      (Primrec.const 0)
  exact Primrec.nat_add.comp hpart1 hpart2

private lemma primrec_numHi : Primrec numHi := by
  have heq : numHi = fun s => numLo s + cond (decide (s.length % 2 = 0)) 4 3 := by
    funext s
    simp only [numHi]
    by_cases h : s.length % 2 = 0 <;> simp [h]
  rw [heq]
  refine Primrec.nat_add.comp primrec_numLo ?_
  exact Primrec.cond
    (primrec_decide_eq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
      (Primrec.const 0))
    (Primrec.const 4) (Primrec.const 3)

private lemma primrec_compatCols : Primrec₂ compatCols := by
  have heq : (fun p : List Bool × List Bool => compatCols p.1 p.2) =
      fun p => (List.range p.1.length).foldl
        (fun acc n =>
          cond acc
            (cond (decide (numLo (colPrefix p.1 n) ≤ numHi (colPrefix p.2 n)))
              (decide (numLo (colPrefix p.2 n) ≤ numHi (colPrefix p.1 n))) false)
            false)
        true := by
    funext ⟨σ, τ⟩
    simp only [compatCols]
    congr 1
    funext acc n
    cases acc <;> simp only [Bool.true_and, Bool.false_and, Bool.cond_true, Bool.cond_false]
    by_cases h1 : numLo (colPrefix σ n) ≤ numHi (colPrefix τ n) <;>
      by_cases h2 : numLo (colPrefix τ n) ≤ numHi (colPrefix σ n) <;>
      simp [h1, h2]
  show Primrec (fun p : List Bool × List Bool => compatCols p.1 p.2)
  rw [heq]
  have hstep : Primrec₂ (fun (p : List Bool × List Bool) (an : Bool × ℕ) =>
      cond an.1
        (cond (decide (numLo (colPrefix p.1 an.2) ≤ numHi (colPrefix p.2 an.2)))
          (decide (numLo (colPrefix p.2 an.2) ≤ numHi (colPrefix p.1 an.2))) false)
        false) := by
    have hc1 : Primrec (fun q : (List Bool × List Bool) × (Bool × ℕ) => colPrefix q.1.1 q.2.2) :=
      primrec_colPrefix.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have hc2 : Primrec (fun q : (List Bool × List Bool) × (Bool × ℕ) => colPrefix q.1.2 q.2.2) :=
      primrec_colPrefix.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have hle1 : Primrec (fun q : (List Bool × List Bool) × (Bool × ℕ) =>
        decide (numLo (colPrefix q.1.1 q.2.2) ≤ numHi (colPrefix q.1.2 q.2.2))) :=
      primrec_decide_le.comp (primrec_numLo.comp hc1) (primrec_numHi.comp hc2)
    have hle2 : Primrec (fun q : (List Bool × List Bool) × (Bool × ℕ) =>
        decide (numLo (colPrefix q.1.2 q.2.2) ≤ numHi (colPrefix q.1.1 q.2.2))) :=
      primrec_decide_le.comp (primrec_numLo.comp hc2) (primrec_numHi.comp hc1)
    exact Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.cond hle1 hle2 (Primrec.const false))
      (Primrec.const false)
  exact Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.const true) hstep

private def stepPrefixCode (p : ℕ) : ℕ :=
  let (prev, bit) := Nat.unpair p
  match Encodable.decode (α := List Bool) prev with
  | none => 0
  | some l => Encodable.encode (l ++ [decide (bit ≠ 0)])

private lemma primrec_stepPrefixCode : Primrec stepPrefixCode := by
  have hdec : Primrec (fun p : ℕ => Encodable.decode (α := List Bool) (Nat.unpair p).1) :=
    Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)
  have hbit : Primrec (fun p : ℕ => decide ((Nat.unpair p).2 ≠ 0)) := by
    have heq : (fun p : ℕ => decide ((Nat.unpair p).2 ≠ 0)) =
        fun p => !(decide ((Nat.unpair p).2 = 0)) := by
      funext p; by_cases h : (Nat.unpair p).2 = 0 <;> simp [h]
    rw [heq]
    exact Primrec.not.comp
      (primrec_decide_eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0))
  have hsome : Primrec₂ (fun (p : ℕ) (l : List Bool) =>
      Encodable.encode (l ++ [decide ((Nat.unpair p).2 ≠ 0)])) :=
    Primrec.encode.comp (Primrec.list_concat.comp Primrec.snd (hbit.comp Primrec.fst))
  have hmain : Primrec (fun p : ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) (Nat.unpair p).1) 0
        (fun l => Encodable.encode (l ++ [decide ((Nat.unpair p).2 ≠ 0)]))) :=
    Primrec.option_casesOn hdec (Primrec.const 0) hsome
  exact hmain.of_eq fun p => by
    simp only [stepPrefixCode]
    cases Encodable.decode (α := List Bool) (Nat.unpair p).1 <;> rfl

private lemma recursiveIn_initialSegment_encode (p : ℕ → Bool) :
    Nat.RecursiveIn ({(pathOracle p : ℕ →. ℕ)} : Set (ℕ →. ℕ))
      (fun L => Part.some (Encodable.encode (initialSegment p L))) := by
  let g : ℕ →. ℕ := pathOracle p
  have hstep_nat : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ)) (fun q => Part.some (stepPrefixCode q)) :=
    Nat.Primrec.recursiveIn (Primrec.nat_iff.mp primrec_stepPrefixCode)
  have h_y : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ)) (fun q => Part.some (Nat.unpair (Nat.unpair q).2).1) :=
    Nat.Primrec.recursiveIn (Primrec.nat_iff.mp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  have h_i : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ)) (fun q => Part.some (Nat.unpair (Nat.unpair q).2).2) :=
    Nat.Primrec.recursiveIn (Primrec.nat_iff.mp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  have hbind_some : ∀ {α β : Type} (a : α) (f : α → Part β), (Part.some a >>= f) = f a := by
    intro α β a f
    apply Part.ext; intro z; simp
  have h_bit : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ))
      (fun q => g (Nat.unpair (Nat.unpair q).2).1) := by
    have hc := Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle g (Set.mem_singleton g)) h_y
    exact Nat.RecursiveIn.of_eq hc fun q => hbind_some _ (fun x => g x)
  have h_pair : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ))
      (fun q => Nat.pair <$> Part.some (Nat.unpair (Nat.unpair q).2).2 <*>
        g (Nat.unpair (Nat.unpair q).2).1) :=
    Nat.RecursiveIn.pair h_i h_bit
  have h_rec_step : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ))
      (fun q => (Nat.pair <$> Part.some (Nat.unpair (Nat.unpair q).2).2 <*>
        g (Nat.unpair (Nat.unpair q).2).1) >>= fun x => Part.some (stepPrefixCode x)) :=
    Nat.RecursiveIn.comp hstep_nat h_pair
  have h_base : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ))
      (fun _ => Part.some (Encodable.encode ([] : List Bool))) :=
    Nat.Primrec.recursiveIn (Primrec.nat_iff.mp (Primrec.const (Encodable.encode ([] : List Bool))))
  have h_prec := Nat.RecursiveIn.prec h_base h_rec_step
  have h_mkpair : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ)) (fun L => Part.some (Nat.pair 0 L)) :=
    Nat.Primrec.recursiveIn (Primrec.nat_iff.mp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id))
  have h_comp := Nat.RecursiveIn.comp h_prec h_mkpair
  have hstep_eval : ∀ (y i : ℕ),
      ((Nat.pair <$> Part.some i <*> pathOracle p y) >>= fun x => Part.some (stepPrefixCode x)) =
        Part.some (stepPrefixCode (Nat.pair i (p y).toNat)) := by
    intro y i
    apply Part.ext; intro z
    simp [pathOracle, Seq.seq, Functor.map, Part.map]
  refine Nat.RecursiveIn.of_eq h_comp fun L => ?_
  rw [hbind_some]
  simp only [Nat.unpair_pair]
  induction L with
  | zero => rfl
  | succ y ih =>
      dsimp only
      rw [ih, hbind_some]
      dsimp only [g]
      rw [hstep_eval]
      congr 1
      simp only [stepPrefixCode, Nat.unpair_pair, Encodable.encodek]
      congr 1
      have hdec : decide ((p y).toNat ≠ 0) = p y := by cases p y <;> decide
      rw [hdec]
      apply List.ext_getElem
      · simp [initialSegment]
      · intro j hj1 hj2
        simp only [initialSegment, List.getElem_ofFn]
        by_cases hjy : j < y
        · rw [List.getElem_append_left (by simp; exact hjy)]
          simp
        · have hj_eq : j = y := by simp [initialSegment] at hj2; omega
          subst hj_eq
          rw [List.getElem_append_right (by simp)]
          simp

private def lenOfCode (n : ℕ) : ℕ :=
  match Encodable.decode (α := List Bool) n with
  | none => 0
  | some σ => σ.length

private def evalCompatCode (q : ℕ) : ℕ :=
  let (cσ, cτ) := Nat.unpair q
  match Encodable.decode (α := List Bool) cσ, Encodable.decode (α := List Bool) cτ with
  | some σ, some τ => (compatCols σ τ).toNat
  | _, _ => 0

private lemma primrec_lenOfCode : Primrec lenOfCode := by
  have hsome : Primrec₂ (fun (_ : ℕ) (σ : List Bool) => σ.length) :=
    Primrec.list_length.comp Primrec.snd
  have h : Primrec (fun n : ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) n) 0
        (fun σ => σ.length)) :=
    Primrec.option_casesOn Primrec.decode (Primrec.const 0) hsome
  exact h.of_eq fun n => by
    simp only [lenOfCode]
    cases Encodable.decode (α := List Bool) n <;> rfl

private lemma primrec_evalCompatCode : Primrec evalCompatCode := by
  have hdec1 : Primrec (fun q : ℕ => Encodable.decode (α := List Bool) (Nat.unpair q).1) :=
    Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)
  have hdec2 : Primrec (fun q : ℕ => Encodable.decode (α := List Bool) (Nat.unpair q).2) :=
    Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)
  have hinner : Primrec₂ (fun (p : ℕ × List Bool) (τ : List Bool) => (compatCols p.2 τ).toNat) :=
    primrec_bool_toNat.comp (primrec_compatCols.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have houter : Primrec₂ (fun (q : ℕ) (σ : List Bool) =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) (Nat.unpair q).2) 0
        (fun τ => (compatCols σ τ).toNat)) :=
    Primrec.option_casesOn (hdec2.comp Primrec.fst) (Primrec.const 0) hinner
  have h : Primrec (fun q : ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) (Nat.unpair q).1) 0
        fun σ =>
          Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) (Nat.unpair q).2) 0
            fun τ => (compatCols σ τ).toNat) :=
    Primrec.option_casesOn hdec1 (Primrec.const 0) houter
  exact h.of_eq fun q => by
    simp only [evalCompatCode]
    cases Encodable.decode (α := List Bool) (Nat.unpair q).1 <;>
      cases Encodable.decode (α := List Bool) (Nat.unpair q).2 <;> rfl

lemma turingReducible_treeOfPath (p : ℕ → Bool) :
    TuringReducible (treeOracle (treeOfPath p)) (pathOracle p) := by
  let g : ℕ →. ℕ := pathOracle p
  let f : ℕ →. ℕ := treeOracle (treeOfPath p)
  change RecursiveIn ({g} : Set (ℕ →. ℕ)) f
  rw [RecursiveIn.iff_nat]
  have h_id : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ)) (fun n => Part.some n) :=
    Nat.Primrec.recursiveIn (Primrec.nat_iff.mp Primrec.id)
  have h_len : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ)) (fun n => Part.some (lenOfCode n)) :=
    Nat.Primrec.recursiveIn (Primrec.nat_iff.mp primrec_lenOfCode)
  have h_pref : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ))
      (fun n => Part.some (Encodable.encode (initialSegment p (lenOfCode n)))) := by
    have hcomp := Nat.RecursiveIn.comp (recursiveIn_initialSegment_encode p) h_len
    exact Nat.RecursiveIn.of_eq hcomp fun n => by
      apply Part.ext; intro z; simp
  have h_pair := Nat.RecursiveIn.pair h_id h_pref
  have h_eval : Nat.RecursiveIn ({g} : Set (ℕ →. ℕ)) (fun q => Part.some (evalCompatCode q)) :=
    Nat.Primrec.recursiveIn (Primrec.nat_iff.mp primrec_evalCompatCode)
  have h_all := Nat.RecursiveIn.comp h_eval h_pair
  refine Nat.RecursiveIn.of_eq h_all fun n => ?_
  have hlhs : ((Nat.pair <$> Part.some n <*> Part.some (Encodable.encode (initialSegment p (lenOfCode n)))) >>=
      fun q => Part.some (evalCompatCode q)) =
      Part.some (evalCompatCode (Nat.pair n (Encodable.encode (initialSegment p (lenOfCode n))))) := by
    apply Part.ext; intro z
    simp [Seq.seq, Functor.map, Part.map]
  rw [hlhs]
  change Part.some (evalCompatCode (Nat.pair n (Encodable.encode (initialSegment p (lenOfCode n))))) =
    treeOracle (treeOfPath p) n
  unfold treeOracle
  cases hd : Encodable.decode (α := List Bool) n with
  | none =>
      simp [evalCompatCode, Nat.unpair_pair, hd]
  | some σ =>
      simp only [evalCompatCode, Nat.unpair_pair, hd, lenOfCode, Encodable.encodek]
      congr 1
      by_cases hmem : σ ∈ treeOfPath p
      · have hc : compatCols σ (initialSegment p σ.length) = true := hmem
        simp [hmem, hc]
      · have hc : compatCols σ (initialSegment p σ.length) = false := by
          cases hval : compatCols σ (initialSegment p σ.length)
          · rfl
          · exact False.elim (hmem hval)
        simp [hmem, hc]

/-- For every `x ∈ [0, 1]^ℕ`, the signed-digit representation set `S_x x` is pre-pointable. -/
theorem prePointable_S_x (x : HilbertCube) : PrePointable (S_x x) := by
  intro p hp
  exact ⟨treeOfPath p, isTree_treeOfPath p, turingReducible_treeOfPath p, branches_treeOfPath hp⟩

end MO336034.PrePointable

/-! ===== MO336034/NotPointable.lean ===== -/

namespace MO336034.NotPointable

open Filter Topology OMA.S_mo_336034 MO336034.PoincareMiranda MO336034.Codes MO336034.SignedDigit
open scoped Classical

noncomputable section

/-! ### 1. Explicit continuous distance to a closed set on the Hilbert cube -/

def hDist (x y : HilbertCube) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * |(x n : ℝ) - (y n : ℝ)|

lemma hDist_term_nonneg (x y : HilbertCube) (n : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ n * |(x n : ℝ) - (y n : ℝ)| := by
  positivity

lemma hDist_term_le (x y : HilbertCube) (n : ℕ) :
    (1 / 2 : ℝ) ^ n * |(x n : ℝ) - (y n : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
  have habs : |(x n : ℝ) - (y n : ℝ)| ≤ 1 := by
    have hx := Set.mem_Icc.mp (x n).property
    have hy := Set.mem_Icc.mp (y n).property
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  calc (1 / 2 : ℝ) ^ n * |(x n : ℝ) - (y n : ℝ)|
      ≤ (1 / 2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (1 / 2 : ℝ) ^ n := mul_one _

lemma hDist_summable (x y : HilbertCube) :
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * |(x n : ℝ) - (y n : ℝ)|) :=
  Summable.of_nonneg_of_le (hDist_term_nonneg x y) (hDist_term_le x y)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

lemma hDist_nonneg (x y : HilbertCube) : 0 ≤ hDist x y :=
  tsum_nonneg (hDist_term_nonneg x y)

lemma hDist_self (x : HilbertCube) : hDist x x = 0 := by
  unfold hDist
  have : (fun n : ℕ => (1 / 2 : ℝ) ^ n * |(x n : ℝ) - (x n : ℝ)|) = fun _ => 0 := by
    funext n; simp
  rw [this, tsum_zero]

lemma hDist_triangle (x y z : HilbertCube) : hDist x z ≤ hDist x y + hDist y z := by
  unfold hDist
  rw [← (hDist_summable x y).tsum_add (hDist_summable y z)]
  refine (hDist_summable x z).tsum_le_tsum (fun n => ?_)
    ((hDist_summable x y).add (hDist_summable y z))
  have htri : |(x n : ℝ) - (z n : ℝ)| ≤ |(x n : ℝ) - (y n : ℝ)| + |(y n : ℝ) - (z n : ℝ)| :=
    abs_sub_le (x n : ℝ) (y n : ℝ) (z n : ℝ)
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  calc (1 / 2 : ℝ) ^ n * |(x n : ℝ) - (z n : ℝ)|
      ≤ (1 / 2 : ℝ) ^ n * (|(x n : ℝ) - (y n : ℝ)| + |(y n : ℝ) - (z n : ℝ)|) :=
        mul_le_mul_of_nonneg_left htri hp
    _ = (1 / 2 : ℝ) ^ n * |(x n : ℝ) - (y n : ℝ)| +
        (1 / 2 : ℝ) ^ n * |(y n : ℝ) - (z n : ℝ)| := mul_add _ _ _

lemma continuous_hDist_left (y : HilbertCube) : Continuous (fun x : HilbertCube => hDist x y) := by
  refine continuous_tsum (fun n => ?_)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) (fun n x => ?_)
  · refine continuous_const.mul ?_
    have hcoord : Continuous (fun x : HilbertCube => (x n : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply n)
    exact continuous_abs.comp (hcoord.sub continuous_const)
  · rw [Real.norm_eq_abs, abs_of_nonneg (hDist_term_nonneg x y n)]
    exact hDist_term_le x y n

def distToClosed (C : Set HilbertCube) (x : HilbertCube) : ℝ :=
  if C.Nonempty then sInf ((fun y => hDist x y) '' C) else 1

lemma distToClosed_nonneg (C : Set HilbertCube) (x : HilbertCube) : 0 ≤ distToClosed C x := by
  unfold distToClosed
  split_ifs with hne
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨y, _, rfl⟩
    exact hDist_nonneg x y
  · norm_num

lemma distToClosed_eq_zero_of_mem {C : Set HilbertCube} {x : HilbertCube} (hx : x ∈ C) :
    distToClosed C x = 0 := by
  have hne : C.Nonempty := ⟨x, hx⟩
  simp only [distToClosed, if_pos hne]
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨x, hx, hDist_self x⟩
    rintro _ ⟨y, _, rfl⟩
    exact hDist_nonneg x y
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨y, _, rfl⟩
    exact hDist_nonneg x y

lemma distToClosed_le_add (C : Set HilbertCube) (x₁ x₂ : HilbertCube) :
    distToClosed C x₁ ≤ distToClosed C x₂ + hDist x₁ x₂ := by
  unfold distToClosed
  split_ifs with hne
  · have hbdd1 : BddBelow ((fun y => hDist x₁ y) '' C) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hDist_nonneg x₁ y⟩
    have hne2 : ((fun y => hDist x₂ y) '' C).Nonempty := hne.image _
    have hle : sInf ((fun y => hDist x₁ y) '' C) - hDist x₁ x₂ ≤
        sInf ((fun y => hDist x₂ y) '' C) := by
      refine le_csInf hne2 ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 : sInf ((fun y => hDist x₁ y) '' C) ≤ hDist x₁ y := csInf_le hbdd1 ⟨y, hy, rfl⟩
      have htri := hDist_triangle x₁ x₂ y
      linarith
    linarith
  · linarith [hDist_nonneg x₁ x₂]

lemma continuous_distToClosed (C : Set HilbertCube) : Continuous (distToClosed C) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcont0 : ContinuousAt (fun x => hDist x x₀) x₀ := (continuous_hDist_left x₀).continuousAt
  have hnhds := (Metric.continuousAt_iff'.mp hcont0) ε hε
  filter_upwards [hnhds] with x hx
  have hsymm : hDist x₀ x = hDist x x₀ := by
    unfold hDist
    congr 1; funext n; rw [abs_sub_comm]
  rw [hDist_self, Real.dist_eq, sub_zero, abs_of_nonneg (hDist_nonneg x x₀)] at hx
  have h1 := distToClosed_le_add C x x₀
  have h2 := distToClosed_le_add C x₀ x
  rw [hsymm] at h2
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma mem_of_distToClosed_eq_zero {C : Set HilbertCube} (hC : IsClosed C)
    {x : HilbertCube} (h0 : distToClosed C x = 0) : x ∈ C := by
  by_contra hnot
  have hopen : IsOpen Cᶜ := hC.isOpen_compl
  have hmem : Cᶜ ∈ 𝓝 x := hopen.mem_nhds hnot
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, t, ht, hsub⟩ := hmem
  have hδ : ∀ i : I, ∃ δ : ℝ, 0 < δ ∧
      {r : Set.Icc (0 : ℝ) 1 | |(r : ℝ) - (x i.val : ℝ)| < δ} ⊆ t i.val := by
    intro i
    have hti : t i.val ∈ 𝓝 (x i.val) := ht i.val
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hti
    exact ⟨δ, hδpos, fun r hr => hball hr⟩
  choose δ hδpos hδsub using hδ
  -- Handle empty finite index set I
  by_cases hI : I.Nonempty
  · have hne_img : (I.attach.image δ).Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hI
      exact ⟨δ ⟨i₀, hi₀⟩, Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩⟩
    let δmin : ℝ := (I.attach.image δ).min' hne_img
    have hδmin_pos : 0 < δmin := by
      have hmem' := Finset.min'_mem (I.attach.image δ) hne_img
      rcases Finset.mem_image.mp hmem' with ⟨i, _, hi⟩
      change 0 < (I.attach.image δ).min' hne_img
      rw [← hi]; exact hδpos i
    let M : ℕ := I.sup id
    have hlb : ∀ y ∈ C, (1 / 2 : ℝ) ^ M * δmin ≤ hDist x y := by
      intro y hy
      have hnot_all : ¬ (∀ i ∈ I, y i ∈ t i) := fun hall =>
        (hsub (by simpa [Set.mem_pi] using hall)) hy
      push Not at hnot_all
      obtain ⟨i, hiI, hyni⟩ := hnot_all
      have hge : δ ⟨i, hiI⟩ ≤ |(y i : ℝ) - (x i : ℝ)| := by
        by_contra hlt
        push Not at hlt
        exact hyni (hδsub ⟨i, hiI⟩ hlt)
      have hge_min : δmin ≤ |(x i : ℝ) - (y i : ℝ)| := by
        rw [abs_sub_comm]
        have hle : δmin ≤ δ ⟨i, hiI⟩ :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨i, hiI⟩, Finset.mem_attach _ _, rfl⟩)
        exact le_trans hle hge
      have hiM : i ≤ M := Finset.le_sup (f := id) hiI
      have hpow : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ i :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hiM
      have hterm : (1 / 2 : ℝ) ^ i * |(x i : ℝ) - (y i : ℝ)| ≤ hDist x y :=
        (hDist_summable x y).le_tsum i (fun n _ => hDist_term_nonneg x y n)
      calc (1 / 2 : ℝ) ^ M * δmin
          ≤ (1 / 2 : ℝ) ^ i * |(x i : ℝ) - (y i : ℝ)| :=
            mul_le_mul hpow hge_min hδmin_pos.le (by positivity)
        _ ≤ hDist x y := hterm
    have hpos_dist : 0 < distToClosed C x := by
      unfold distToClosed
      split_ifs with hne
      · have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ M * δmin := by positivity
        refine lt_of_lt_of_le hpos (le_csInf (hne.image _) ?_)
        rintro _ ⟨y, hy, rfl⟩
        exact hlb y hy
      · norm_num
    linarith
  · have hIemp : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    have hCemp : C = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      exact (hsub (by simp [hIemp])) hy
    simp [distToClosed, hCemp] at h0

/-! ### 2. Deciding tree levels and compactness -/

def LevelAllLeft (k L : ℕ) (P : List Bool → Prop) : Prop :=
  ∀ w : List Bool, w.length = L → P w → rhoHi (colPrefix w k) < 2 / 3

def LevelAllRight (k L : ℕ) (P : List Bool → Prop) : Prop :=
  ∀ w : List Bool, w.length = L → P w → 1 / 3 < rhoLo (colPrefix w k)

lemma continuous_initialSegment (L : ℕ) :
    Continuous (fun q : ℕ → Bool => initialSegment q L) := by
  refine continuous_discrete_rng.mpr fun w => ?_
  by_cases hlen : w.length = L
  · have heq : (fun q : ℕ → Bool => initialSegment q L) ⁻¹' {w} =
        ⋂ i : Fin L, (fun q : ℕ → Bool => q i.val) ⁻¹' {w[i.val]'(by omega)} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · intro hq i
        have := congrArg (fun l : List Bool => l.getD i.val false) hq
        have hiw : i.val < w.length := by omega
        simpa [initialSegment, List.getD_eq_getElem?_getD, i.isLt,
          List.getElem?_eq_getElem hiw] using this
      · intro hq
        apply List.ext_getElem
        · simp [initialSegment, hlen]
        · intro j hj1 hj2
          have hjL : j < L := by simpa [initialSegment] using hj1
          simpa [initialSegment] using hq ⟨j, hjL⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_discrete _).preimage (continuous_apply i.val)
  · have hemp : (fun q : ℕ → Bool => initialSegment q L) ⁻¹' {w} = ∅ := by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hq
      exact hlen (by rw [← hq]; simp [initialSegment])
    rw [hemp]; exact isOpen_empty

lemma exists_deciding_level {x : HilbertCube} {A : Set (List Bool)}
    (hTree : IsTree A) (hBr : branches A = S_x x) (k : ℕ) :
    ∃ L : ℕ, LevelAllLeft k L (· ∈ A) ∨ LevelAllRight k L (· ∈ A) := by
  by_cases hhalf : (x k : ℝ) ≤ 1 / 2
  · let F : ℕ → Set (ℕ → Bool) := fun L =>
      {q | initialSegment q L ∈ A ∧ 2 / 3 ≤ rhoHi (colPrefix (initialSegment q L) k)}
    have hF_closed : ∀ L, IsClosed (F L) := by
      intro L
      have heq : F L = (fun q : ℕ → Bool => initialSegment q L) ⁻¹'
          {w : List Bool | w ∈ A ∧ 2 / 3 ≤ rhoHi (colPrefix w k)} := rfl
      rw [heq]
      exact (isClosed_discrete _).preimage (continuous_initialSegment L)
    have hF_dir : Directed (· ⊇ ·) F := by
      intro L₁ L₂
      refine ⟨max L₁ L₂, ?_, ?_⟩
      · intro q hq
        have hpref : initialSegment q L₁ <+: initialSegment q (max L₁ L₂) := by
          refine ⟨List.ofFn (fun i : Fin (max L₁ L₂ - L₁) => q (L₁ + i.val)), ?_⟩
          apply List.ext_getElem
          · simp [initialSegment]
          · intro j hj1 hj2
            simp only [initialSegment, List.getElem_ofFn]
            by_cases hj : j < L₁
            · rw [List.getElem_append_left (by simp; exact hj)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show L₁ + (j - L₁) = j by omega]
        refine ⟨hTree _ _ hq.1 hpref, le_trans hq.2 ?_⟩
        exact rhoHi_anti_prefix (colPrefix_isPrefix_of_isPrefix hpref k)
      · intro q hq
        have hpref : initialSegment q L₂ <+: initialSegment q (max L₁ L₂) := by
          refine ⟨List.ofFn (fun i : Fin (max L₁ L₂ - L₂) => q (L₂ + i.val)), ?_⟩
          apply List.ext_getElem
          · simp [initialSegment]
          · intro j hj1 hj2
            simp only [initialSegment, List.getElem_ofFn]
            by_cases hj : j < L₂
            · rw [List.getElem_append_left (by simp; exact hj)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show L₂ + (j - L₂) = j by omega]
        refine ⟨hTree _ _ hq.1 hpref, le_trans hq.2 ?_⟩
        exact rhoHi_anti_prefix (colPrefix_isPrefix_of_isPrefix hpref k)
    have hF_emp : ∃ L, F L = ∅ := by
      by_contra hall
      push Not at hall
      have hne : ∀ L, (F L).Nonempty := hall
      obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F hF_dir hne (fun L => (hF_closed L).isCompact) hF_closed
      have hqBr : q ∈ branches A := fun L => (Set.mem_iInter.mp hq L).1
      rw [hBr] at hqBr
      have hxk : rho (col q k) = (x k : ℝ) := hqBr k
      let L₀ := Nat.pair k 6 + 1
      have hqL₀ := (Set.mem_iInter.mp hq L₀).2
      rw [colPrefix_initialSegment] at hqL₀
      have hcl : 6 < colLen L₀ k := (lt_colLen_iff L₀ k 6).mpr (Nat.lt_succ_self _)
      have hdiv : 3 ≤ (initialSegment (col q k) (colLen L₀ k)).length / 2 := by
        simp [initialSegment]; omega
      have hw : rhoHi (initialSegment (col q k) (colLen L₀ k)) -
          rhoLo (initialSegment (col q k) (colLen L₀ k)) ≤ (1 / 2 : ℝ) ^ 3 :=
        le_trans (rhoHi_sub_rhoLo_le _) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv)
      have hlo := rhoLo_le_rho_of_prefix (col q k) (colLen L₀ k)
      linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    obtain ⟨L, hL⟩ := hF_emp
    refine ⟨L, Or.inl fun w hlen hwA => ?_⟩
    by_contra hge
    push Not at hge
    let q := extendBits w false
    have hinit : initialSegment q L = w := by
      apply List.ext_getElem
      · simp [initialSegment, hlen]
      · intro j hj1 hj2
        have hjw : j < w.length := hj2
        simp [initialSegment, q, extendBits, hjw]
    have hqF : q ∈ F L := ⟨hinit.symm ▸ hwA, hinit.symm ▸ hge⟩
    rw [hL] at hqF
    exact hqF
  · push Not at hhalf
    let F : ℕ → Set (ℕ → Bool) := fun L =>
      {q | initialSegment q L ∈ A ∧ rhoLo (colPrefix (initialSegment q L) k) ≤ 1 / 3}
    have hF_closed : ∀ L, IsClosed (F L) := by
      intro L
      have heq : F L = (fun q : ℕ → Bool => initialSegment q L) ⁻¹'
          {w : List Bool | w ∈ A ∧ rhoLo (colPrefix w k) ≤ 1 / 3} := rfl
      rw [heq]
      exact (isClosed_discrete _).preimage (continuous_initialSegment L)
    have hF_dir : Directed (· ⊇ ·) F := by
      intro L₁ L₂
      refine ⟨max L₁ L₂, ?_, ?_⟩
      · intro q hq
        have hpref : initialSegment q L₁ <+: initialSegment q (max L₁ L₂) := by
          refine ⟨List.ofFn (fun i : Fin (max L₁ L₂ - L₁) => q (L₁ + i.val)), ?_⟩
          apply List.ext_getElem
          · simp [initialSegment]
          · intro j hj1 hj2
            simp only [initialSegment, List.getElem_ofFn]
            by_cases hj : j < L₁
            · rw [List.getElem_append_left (by simp; exact hj)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show L₁ + (j - L₁) = j by omega]
        refine ⟨hTree _ _ hq.1 hpref, le_trans ?_ hq.2⟩
        exact rhoLo_mono_prefix (colPrefix_isPrefix_of_isPrefix hpref k)
      · intro q hq
        have hpref : initialSegment q L₂ <+: initialSegment q (max L₁ L₂) := by
          refine ⟨List.ofFn (fun i : Fin (max L₁ L₂ - L₂) => q (L₂ + i.val)), ?_⟩
          apply List.ext_getElem
          · simp [initialSegment]
          · intro j hj1 hj2
            simp only [initialSegment, List.getElem_ofFn]
            by_cases hj : j < L₂
            · rw [List.getElem_append_left (by simp; exact hj)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show L₂ + (j - L₂) = j by omega]
        refine ⟨hTree _ _ hq.1 hpref, le_trans ?_ hq.2⟩
        exact rhoLo_mono_prefix (colPrefix_isPrefix_of_isPrefix hpref k)
    have hF_emp : ∃ L, F L = ∅ := by
      by_contra hall
      push Not at hall
      have hne : ∀ L, (F L).Nonempty := hall
      obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F hF_dir hne (fun L => (hF_closed L).isCompact) hF_closed
      have hqBr : q ∈ branches A := fun L => (Set.mem_iInter.mp hq L).1
      rw [hBr] at hqBr
      have hxk : rho (col q k) = (x k : ℝ) := hqBr k
      let L₀ := Nat.pair k 6 + 1
      have hqL₀ := (Set.mem_iInter.mp hq L₀).2
      rw [colPrefix_initialSegment] at hqL₀
      have hcl : 6 < colLen L₀ k := (lt_colLen_iff L₀ k 6).mpr (Nat.lt_succ_self _)
      have hdiv : 3 ≤ (initialSegment (col q k) (colLen L₀ k)).length / 2 := by
        simp [initialSegment]; omega
      have hw : rhoHi (initialSegment (col q k) (colLen L₀ k)) -
          rhoLo (initialSegment (col q k) (colLen L₀ k)) ≤ (1 / 2 : ℝ) ^ 3 :=
        le_trans (rhoHi_sub_rhoLo_le _) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv)
      have hhi := rho_le_rhoHi_of_prefix (col q k) (colLen L₀ k)
      linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    obtain ⟨L, hL⟩ := hF_emp
    refine ⟨L, Or.inr fun w hlen hwA => ?_⟩
    by_contra hle
    push Not at hle
    let q := extendBits w false
    have hinit : initialSegment q L = w := by
      apply List.ext_getElem
      · simp [initialSegment, hlen]
      · intro j hj1 hj2
        have hjw : j < w.length := hj2
        simp [initialSegment, q, extendBits, hjw]
    have hqF : q ∈ F L := ⟨hinit.symm ▸ hwA, hinit.symm ▸ hle⟩
    rw [hL] at hqF
    exact hqF

/-! ### 3. Diagonal open sets `P_s`, `Q_s` and Poincaré–Miranda construction -/

def PrefixDecides (c : OracleCode) (k : ℕ) (τ : List Bool) (L : ℕ) (b : Bool) : Prop :=
  ∃ val : List Bool → ℕ,
    (∀ w : List Bool, w.length ≤ L →
      val w ∈ evalCode c (finOracle τ) (Encodable.encode w) ∧ (val w = 0 ∨ val w = 1)) ∧
    (∀ j < L, ¬ LevelAllLeft k j (fun w => val w = 1) ∧ ¬ LevelAllRight k j (fun w => val w = 1)) ∧
    if b = false then
      LevelAllLeft k L (fun w => val w = 1)
    else
      ¬ LevelAllLeft k L (fun w => val w = 1) ∧ LevelAllRight k L (fun w => val w = 1)

def diagP (c : OracleCode) (σ : List Bool) (k : ℕ) : Set HilbertCube :=
  {y | (y k : ℝ) < 3 / 4} ∩
    ⋃ τ ∈ {τ : List Bool | σ <+: τ ∧ ∃ L, PrefixDecides c k τ L false}, cylOpen τ

def diagQ (c : OracleCode) (σ : List Bool) (k : ℕ) : Set HilbertCube :=
  {y | 1 / 4 < (y k : ℝ)} ∩
    ⋃ τ ∈ {τ : List Bool | σ <+: τ ∧ ∃ L, PrefixDecides c k τ L true}, cylOpen τ

lemma isOpen_diagP (c : OracleCode) (σ : List Bool) (k : ℕ) : IsOpen (diagP c σ k) := by
  refine IsOpen.inter ?_ (isOpen_biUnion fun τ _ => isOpen_cylOpen τ)
  exact isOpen_Iio.preimage
    (continuous_subtype_val.comp (continuous_apply k : Continuous fun y : HilbertCube => y k))

lemma isOpen_diagQ (c : OracleCode) (σ : List Bool) (k : ℕ) : IsOpen (diagQ c σ k) := by
  refine IsOpen.inter ?_ (isOpen_biUnion fun τ _ => isOpen_cylOpen τ)
  exact isOpen_Ioi.preimage
    (continuous_subtype_val.comp (continuous_apply k : Continuous fun y : HilbertCube => y k))

def pairIdx (s : OracleCode × List Bool) : ℕ :=
  Nat.pair (encodeCode s.1) (Encodable.encode s.2)

lemma pairIdx_injective : Function.Injective pairIdx := by
  intro s₁ s₂ h
  have h1 : encodeCode s₁.1 = encodeCode s₂.1 := by
    simpa [pairIdx, Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) h
  have h2 : Encodable.encode s₁.2 = Encodable.encode s₂.2 := by
    simpa [pairIdx, Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) h
  exact Prod.ext (encodeCode_injective h1) (Encodable.encode_injective h2)

lemma exists_not_pointable_point :
    ∃ x : HilbertCube, ¬ Pointable (S_x x) := by
  classical
  let g : ℕ → HilbertCube → ℝ := fun n y =>
    if h : ∃ s : OracleCode × List Bool, pairIdx s = n then
      let s := Classical.choose h
      distToClosed (diagQ s.1 s.2 n)ᶜ y - distToClosed (diagP s.1 s.2 n)ᶜ y
    else
      (y n : ℝ) - 1 / 2
  have hg_cont : ∀ n, Continuous (g n) := by
    intro n
    by_cases h : ∃ s : OracleCode × List Bool, pairIdx s = n
    · have heq : g n = fun y =>
          distToClosed (diagQ (Classical.choose h).1 (Classical.choose h).2 n)ᶜ y -
          distToClosed (diagP (Classical.choose h).1 (Classical.choose h).2 n)ᶜ y := by
        funext y; simp only [g, dif_pos h]
      rw [heq]
      exact (continuous_distToClosed _).sub (continuous_distToClosed _)
    · have heq : g n = fun y => (y n : ℝ) - 1 / 2 := by funext y; simp only [g, dif_neg h]
      rw [heq]
      exact (continuous_subtype_val.comp
        (continuous_apply n : Continuous fun y : HilbertCube => y n)).sub continuous_const
  have hg_zero : ∀ n y, (y n : ℝ) = 0 → g n y ≤ 0 := by
    intro n y hy0
    by_cases h : ∃ s : OracleCode × List Bool, pairIdx s = n
    · simp only [g, dif_pos h]
      let s := Classical.choose h
      have hnotQ : y ∈ (diagQ s.1 s.2 n)ᶜ := by
        intro hyQ
        have : (1 / 4 : ℝ) < (y n : ℝ) := hyQ.1
        linarith
      rw [distToClosed_eq_zero_of_mem hnotQ, zero_sub]
      linarith [distToClosed_nonneg (diagP s.1 s.2 n)ᶜ y]
    · simp only [g, dif_neg h, hy0]; norm_num
  have hg_one : ∀ n y, (y n : ℝ) = 1 → 0 ≤ g n y := by
    intro n y hy1
    by_cases h : ∃ s : OracleCode × List Bool, pairIdx s = n
    · simp only [g, dif_pos h]
      let s := Classical.choose h
      have hnotP : y ∈ (diagP s.1 s.2 n)ᶜ := by
        intro hyP
        have : (y n : ℝ) < 3 / 4 := hyP.1
        linarith
      rw [distToClosed_eq_zero_of_mem hnotP, sub_zero]
      exact distToClosed_nonneg (diagQ s.1 s.2 n)ᶜ y
    · simp only [g, dif_neg h, hy1]; norm_num
  obtain ⟨x, hx⟩ := poincare_miranda_hilbert g hg_cont hg_zero hg_one
  refine ⟨x, ?_⟩
  rintro ⟨A, ⟨hTree, hA_red⟩, hBr⟩
  have hBr' : branches A = S_x x := hBr.symm
  -- Cover S_x_int x by E c = {p | evalCode c (pathOracle p) = treeOracle A}
  let E : OracleCode → Set (ℕ → Bool) := fun c => {p | evalCode c (pathOracle p) = treeOracle A}
  have hcov : S_x_int x ⊆ ⋃ c, E c := by
    intro p hp
    have hred : TuringReducible (treeOracle A) (pathOracle p) := hA_red p (hBr ▸ hp.1)
    obtain ⟨c, hc⟩ := turingReducible_iff_exists_code.mp hred
    exact Set.mem_iUnion.mpr ⟨c, hc⟩
  obtain ⟨c, σ, hσ_ne, hdense⟩ := baire_S_x_int E hcov
  let k := pairIdx (c, σ)
  have hex : ∃ s : OracleCode × List Bool, pairIdx s = k := ⟨(c, σ), rfl⟩
  have hchoose_eq : Classical.choose hex = (c, σ) :=
    pairIdx_injective (Classical.choose_spec hex)
  have hgk : distToClosed (diagQ c σ k)ᶜ x = distToClosed (diagP c σ k)ᶜ x := by
    have h0 := hx k
    simp only [g, dif_pos hex, hchoose_eq] at h0
    linarith
  -- Key helper: any τ ⪰ σ with x ∈ cylOpen τ and PrefixDecides c k τ L b forces A's exact least level
  have hdecide_match : ∀ τ L b, σ <+: τ → x ∈ cylOpen τ → PrefixDecides c k τ L b →
      (∀ j < L, ¬ LevelAllLeft k j (· ∈ A) ∧ ¬ LevelAllRight k j (· ∈ A)) ∧
      (if b = false then LevelAllLeft k L (· ∈ A)
       else ¬ LevelAllLeft k L (· ∈ A) ∧ LevelAllRight k L (· ∈ A)) := by
    intro τ L b hpref hxτ ⟨val, hval, hbelow, hat⟩
    obtain ⟨p, hpInt, hpInit, hpE⟩ := hdense τ hpref ((mem_cylOpen_iff x τ).mp hxτ)
    have hagree : ∀ w : List Bool, w.length ≤ L → (val w = 1 ↔ w ∈ A) := by
      intro w hw
      have hmem1 : val w ∈ evalCode c (finOracle τ) (Encodable.encode w) := (hval w hw).1
      have hmem2 : val w ∈ evalCode c (pathOracle p) (Encodable.encode w) :=
        evalCode_mono (finOracle_le_pathOracle hpInit) c _ _ hmem1
      rw [hpE] at hmem2
      simp only [treeOracle, Encodable.encodek, Part.mem_some_iff] at hmem2
      by_cases hwA : w ∈ A
      · simp [hwA] at hmem2; simp [hwA, hmem2]
      · simp [hwA] at hmem2; simp [hwA, hmem2]
    have hleft_iff' : ∀ j ≤ L, LevelAllLeft k j (fun w => val w = 1) ↔ LevelAllLeft k j (· ∈ A) := by
      intro j hj
      exact ⟨fun h w hlen hwA => h w hlen ((hagree w (hlen ▸ hj)).mpr hwA),
             fun h w hlen hw1 => h w hlen ((hagree w (hlen ▸ hj)).mp hw1)⟩
    have hright_iff' : ∀ j ≤ L, LevelAllRight k j (fun w => val w = 1) ↔ LevelAllRight k j (· ∈ A) := by
      intro j hj
      exact ⟨fun h w hlen hwA => h w hlen ((hagree w (hlen ▸ hj)).mpr hwA),
             fun h w hlen hw1 => h w hlen ((hagree w (hlen ▸ hj)).mp hw1)⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [← hleft_iff' j (le_of_lt hj), ← hright_iff' j (le_of_lt hj)]
      exact hbelow j hj
    · cases b
      · simpa only [↓reduceIte, hleft_iff' L le_rfl] using hat
      · simpa only [Bool.true_eq_false, ↓reduceIte, hleft_iff' L le_rfl, hright_iff' L le_rfl] using hat
  -- Split on whether distToClosed (diagQ c σ k)ᶜ x = 0 or > 0
  by_cases h0 : distToClosed (diagQ c σ k)ᶜ x = 0
  · -- Possibility 1: x ∉ diagQ and x ∉ diagP
    have hnotQ : x ∉ diagQ c σ k :=
      mem_of_distToClosed_eq_zero (isOpen_diagQ c σ k).isClosed_compl h0
    have hnotP : x ∉ diagP c σ k :=
      mem_of_distToClosed_eq_zero (isOpen_diagP c σ k).isClosed_compl (hgk.symm.trans h0)
    -- Extract the actual least deciding level L* of A at coordinate k
    have hexL := exists_deciding_level hTree hBr' k
    let Lstar := Nat.find hexL
    have hLstar_spec : LevelAllLeft k Lstar (· ∈ A) ∨ LevelAllRight k Lstar (· ∈ A) :=
      Nat.find_spec hexL
    have hLstar_min : ∀ j < Lstar, ¬ LevelAllLeft k j (· ∈ A) ∧ ¬ LevelAllRight k j (· ∈ A) := by
      intro j hj
      have hnot := Nat.find_min hexL hj
      push Not at hnot
      exact hnot
    -- Pick any p ∈ [σ] ∩ E c ∩ S_x_int x
    obtain ⟨p, hpInt, hpInit, hpE⟩ := hdense σ List.prefix_rfl hσ_ne
    -- Finite set of codes of all lists of length ≤ Lstar
    let allLists : Finset (List Bool) :=
      (Finset.range (Lstar + 1)).biUnion fun j =>
        (Finset.univ : Finset (Fin j → Bool)).image List.ofFn
    have hmem_allLists : ∀ w : List Bool, w.length ≤ Lstar → w ∈ allLists := by
      intro w hw
      refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hw), ?_⟩
      refine Finset.mem_image.mpr ⟨fun i : Fin w.length => w[i.val], Finset.mem_univ _, ?_⟩
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    let S_codes : Finset ℕ := allLists.image Encodable.encode
    let vals : ℕ → ℕ := fun n =>
      match Encodable.decode (α := List Bool) n with
      | none => 0
      | some w => if w ∈ A then 1 else 0
    have hS_eval : ∀ n ∈ S_codes, vals n ∈ evalCode c (pathOracle p) n := by
      intro n hn
      rw [hpE]
      simp only [treeOracle, vals, Part.mem_some_iff]
      cases Encodable.decode (α := List Bool) n with
      | none => rfl
      | some w => by_cases hwA : w ∈ A <;> simp [hwA]
    obtain ⟨M, hM_ge, hM_use⟩ := evalCode_finite_use_finset c p S_codes vals σ.length hS_eval
    let τ := initialSegment p M
    have hστ : σ <+: τ := by
      have h1 : initialSegment p σ.length <+: initialSegment p M := by
        refine ⟨List.ofFn (fun i : Fin (M - σ.length) => p (σ.length + i.val)), ?_⟩
        apply List.ext_getElem
        · simp [initialSegment]; omega
        · intro j hj1 hj2
          simp only [initialSegment, List.getElem_ofFn]
          by_cases hj : j < σ.length
          · rw [List.getElem_append_left (by simp; exact hj)]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp [show σ.length + (j - σ.length) = j by omega]
      rwa [hpInit] at h1
    have hxτ : x ∈ cylOpen τ := by
      have hlen_τ : τ.length = M := by simp [τ, initialSegment]
      exact (mem_cylOpen_iff x τ).mpr ⟨p, hpInt, by rw [hlen_τ]⟩
    let val : List Bool → ℕ := fun w => if w ∈ A then 1 else 0
    have hval_use : ∀ w : List Bool, w.length ≤ Lstar →
        val w ∈ evalCode c (finOracle τ) (Encodable.encode w) ∧ (val w = 0 ∨ val w = 1) := by
      intro w hw
      have hcode : Encodable.encode w ∈ S_codes :=
        Finset.mem_image.mpr ⟨w, hmem_allLists w hw, rfl⟩
      have h1 := hM_use (Encodable.encode w) hcode
      have hveq : vals (Encodable.encode w) = val w := by simp [vals, val]
      rw [hveq] at h1
      refine ⟨h1, ?_⟩
      by_cases hwA : w ∈ A <;> simp [val, hwA]
    have hval_iff : ∀ w : List Bool, (val w = 1) ↔ (w ∈ A) := by
      intro w; by_cases hwA : w ∈ A <;> simp [val, hwA]
    -- Show x k < 2/3 or 1/3 < x k using a real witness p ∈ branches A = S_x x
    have hpA : initialSegment p Lstar ∈ A := (hBr ▸ hpInt.1) Lstar
    have hp_sand1 : rhoLo (colPrefix (initialSegment p Lstar) k) ≤ (x k : ℝ) := by
      rw [colPrefix_initialSegment, ← hpInt.1 k]
      exact rhoLo_le_rho_of_prefix (col p k) (colLen Lstar k)
    have hp_sand2 : (x k : ℝ) ≤ rhoHi (colPrefix (initialSegment p Lstar) k) := by
      rw [colPrefix_initialSegment, ← hpInt.1 k]
      exact rho_le_rhoHi_of_prefix (col p k) (colLen Lstar k)
    by_cases hLeft : LevelAllLeft k Lstar (· ∈ A)
    · have hxk_lt : (x k : ℝ) < 3 / 4 := by
        have h1 : rhoHi (colPrefix (initialSegment p Lstar) k) < 2 / 3 :=
          hLeft (initialSegment p Lstar) (by simp [initialSegment]) hpA
        linarith
      have hdec : PrefixDecides c k τ Lstar false := by
        refine ⟨val, hval_use, fun j hj => ?_, ?_⟩
        · simpa only [LevelAllLeft, LevelAllRight, hval_iff] using hLstar_min j hj
        · simpa only [↓reduceIte, LevelAllLeft, hval_iff] using hLeft
      exact hnotP ⟨hxk_lt, Set.mem_biUnion (show τ ∈ _ from ⟨hστ, Lstar, hdec⟩) hxτ⟩
    · have hRight : LevelAllRight k Lstar (· ∈ A) :=
        hLstar_spec.resolve_left hLeft
      have hxk_gt : 1 / 4 < (x k : ℝ) := by
        have h1 : 1 / 3 < rhoLo (colPrefix (initialSegment p Lstar) k) :=
          hRight (initialSegment p Lstar) (by simp [initialSegment]) hpA
        linarith
      have hdec : PrefixDecides c k τ Lstar true := by
        refine ⟨val, hval_use, fun j hj => ?_, ?_⟩
        · simpa only [LevelAllLeft, LevelAllRight, hval_iff] using hLstar_min j hj
        · simpa only [Bool.true_eq_false, ↓reduceIte, LevelAllLeft, LevelAllRight, hval_iff] using
            And.intro hLeft hRight
      exact hnotQ ⟨hxk_gt, Set.mem_biUnion (show τ ∈ _ from ⟨hστ, Lstar, hdec⟩) hxτ⟩
  · -- Possibility 2: x ∈ diagP ∩ diagQ → contradiction on A's unique least deciding level
    have hxQ : x ∈ diagQ c σ k := by
      by_contra hnot
      exact h0 (distToClosed_eq_zero_of_mem hnot)
    have hxP : x ∈ diagP c σ k := by
      by_contra hnot
      exact h0 (hgk.trans (distToClosed_eq_zero_of_mem hnot))
    rcases Set.mem_iUnion₂.mp hxP.2 with ⟨τ₁, ⟨hpref₁, L₁, hdec₁⟩, hxτ₁⟩
    rcases Set.mem_iUnion₂.mp hxQ.2 with ⟨τ₂, ⟨hpref₂, L₂, hdec₂⟩, hxτ₂⟩
    obtain ⟨hmin₁, hL₁⟩ := hdecide_match τ₁ L₁ false hpref₁ hxτ₁ hdec₁
    obtain ⟨hmin₂, hL₂⟩ := hdecide_match τ₂ L₂ true hpref₂ hxτ₂ hdec₂
    simp only [↓reduceIte] at hL₁
    simp only [Bool.true_eq_false, ↓reduceIte] at hL₂
    rcases lt_trichotomy L₁ L₂ with hlt | rfl | hgt
    · exact (hmin₂ L₁ hlt).1 hL₁
    · exact hL₂.1 hL₁
    · exact (hmin₁ L₂ hgt).2 hL₂.2

end

end MO336034.NotPointable

/-! ===== MO336034/Main.lean ===== -/

open OMA.S_mo_336034 MO336034.SignedDigit MO336034.PrePointable MO336034.NotPointable

theorem OMA.solution : type_of% @OMA.S_mo_336034.main := by
  obtain ⟨x, hx_not_pt⟩ := exists_not_pointable_point
  exact ⟨S_x x, isClosed_S_x x, prePointable_S_x x, hx_not_pt⟩
