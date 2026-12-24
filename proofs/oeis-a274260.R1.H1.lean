import OMAReductions.R_oeis_a274260_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Sqrt

-- Proof of oeis-a274260.R1.H1

open OMA.S_oeis_a274260

private def noDiv (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => decide (n % (d + 2) ≠ 0) && noDiv n (d + 1)

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDiv n (Nat.sqrt n)

private lemma noDiv_iff (n : ℕ) :
    ∀ k, noDiv n k = true ↔ ∀ d, 2 ≤ d → d ≤ k → ¬ d ∣ n
  | 0 => by simp only [noDiv, true_iff]; intro d hd2 hd0; omega
  | 1 => by simp only [noDiv, true_iff]; intro d hd2 hd1; omega
  | k + 2 => by
    simp only [noDiv, Bool.and_eq_true, decide_eq_true_eq, noDiv_iff n (k + 1),
      Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨hk, hrest⟩ d hd2 hdk
      by_cases heq : d = k + 2
      · subst heq; exact hk
      · exact hrest d hd2 (by omega)
    · intro h
      exact ⟨h (k + 2) (by omega) (le_refl _), fun d hd2 hdk => h d hd2 (by omega)⟩

private lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, noDiv_iff]
  constructor
  · rintro ⟨hn2, hnd⟩
    rw [Nat.prime_def_lt]
    refine ⟨hn2, ?_⟩
    intro m hmlt hm
    by_contra hm1
    have hm2 : 2 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hm; omega
      · omega
    obtain ⟨q, hq⟩ := hm
    have hq2 : 2 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hq; omega
      · rcases eq_or_ne q 1 with rfl | hq1
        · simp at hq; omega
        · omega
    have hmin_sq : min m q * min m q ≤ n := by
      calc min m q * min m q ≤ m * q := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
        _ = n := hq.symm
    have hle_sqrt : min m q ≤ Nat.sqrt n := Nat.le_sqrt.mpr hmin_sq
    rcases le_total m q with hmq | hqm
    · rw [min_eq_left hmq] at hle_sqrt
      exact hnd m hm2 hle_sqrt ⟨q, hq⟩
    · rw [min_eq_right hqm] at hle_sqrt
      exact hnd q hq2 hle_sqrt ⟨m, by rw [Nat.mul_comm]; exact hq⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd2 hds hdvd
    have hsq : d * d ≤ n := Nat.le_sqrt.mp hds
    have hlt : d < n := lt_of_lt_of_le (by omega : d < 2 * d)
      (le_trans (Nat.mul_le_mul_right d hd2) hsq)
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private def primes330 : List ℕ :=
  (List.range 331).filter isPrimeB

private lemma mem_primes330_iff (p : ℕ) : p ∈ primes330 ↔ p ≤ 330 ∧ p.Prime := by
  simp only [primes330, List.mem_filter, List.mem_range, isPrimeB_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

private lemma testBit_or_one_shiftLeft (m k r : ℕ) :
    (m ||| (1 <<< k)).testBit r = (m.testBit r || decide (r = k)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases heq : r = k
  · subst heq; simp
  · have hfalse : (decide (k ≤ r) && (1 : ℕ).testBit (r - k)) = false := by
      by_cases hle : k ≤ r
      · cases hd : r - k with
        | zero => omega
        | succ d => simp [hle, Nat.testBit_succ]
      · simp [hle]
    simp [heq, hfalse]

private lemma testBit_fullMask (p r : ℕ) : ((1 <<< p) - 1).testBit r = decide (r < p) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private def isAdmMasks (masks : List (ℕ × ℕ × ℕ)) (z : ℕ) : Bool :=
  masks.all (fun pfm => (pfm.2.2 ||| (1 <<< (z % pfm.1))) != pfm.2.1)

private def findNext (masks : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, z => if isAdmMasks masks z then some z else findNext masks f (z + 1)

private lemma findNext_spec (masks : List (ℕ × ℕ × ℕ)) :
    ∀ f z0 x, findNext masks f z0 = some x →
      z0 ≤ x ∧ isAdmMasks masks x = true ∧ ∀ z, z0 ≤ z → z < x → isAdmMasks masks z = false
  | 0, _, _, h => nomatch h
  | f + 1, z0, x, h => by
    unfold findNext at h
    cases hadm : isAdmMasks masks z0
    · rw [hadm] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hle, hx, hprev⟩ := findNext_spec masks f (z0 + 1) x h
      refine ⟨by omega, hx, ?_⟩
      intro z hz1 hz2
      by_cases heq : z = z0
      · subst heq; exact hadm
      · exact hprev z (by omega) hz2
    · rw [hadm] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨le_refl _, hadm, fun z h1 h2 => by omega⟩

private def updateMasks (masks : List (ℕ × ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ × ℕ) :=
  masks.map (fun pfm => (pfm.1, pfm.2.1, pfm.2.2 ||| (1 <<< (x % pfm.1))))

private def initMasks : List (ℕ × ℕ × ℕ) :=
  primes330.map (fun p => (p, (1 <<< p) - 1, 1))

private def runSteps : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ × ℕ))
  | 0, last, masks => some (last, masks)
  | k + 1, last, masks =>
    match findNext masks 30 (last + 1) with
    | none => none
    | some x => runSteps k x (updateMasks masks x)

private def findMissing (m : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => if !m.testBit k then some k else findMissing m k

private lemma findMissing_lt (m : ℕ) : ∀ p r, findMissing m p = some r → r < p
  | 0, _, h => nomatch h
  | k + 1, r, h => by
    unfold findMissing at h
    split_ifs at h with hb
    · simp only [Option.some.injEq] at h; omega
    · exact Nat.lt_succ_of_lt (findMissing_lt m k r h)

private def isSatMask (p full m : ℕ) : Bool :=
  match findMissing m p with
  | none => false
  | some r => (m ||| (1 <<< r)) == full

private def runAndCheck : Bool :=
  match runSteps 329 0 initMasks with
  | none => false
  | some (_, masks) =>
    masks.all (fun pfm => if pfm.1 < 100 then isSatMask pfm.1 pfm.2.1 pfm.2.2 else true)

private lemma runAndCheck_eq_true : runAndCheck = true := by
  decide +kernel

private def StateInv (n last : ℕ) (masks : List (ℕ × ℕ × ℕ)) : Prop :=
  (greedyOffsets n).card ≤ n + 1 ∧
  last ∈ greedyOffsets n ∧
  (∀ y ∈ greedyOffsets n, y ≤ last) ∧
  masks.map Prod.fst = primes330 ∧
  ∀ p full m, (p, full, m) ∈ masks →
    full = (1 <<< p) - 1 ∧
    (∀ r, p ≤ r → m.testBit r = false) ∧
    (∀ r < p, m.testBit r = true ↔ ∃ y ∈ greedyOffsets n, y % p = r)

private lemma stateInv_zero : StateInv 0 0 initMasks := by
  refine ⟨by simp [greedyOffsets], by simp [greedyOffsets], by simp [greedyOffsets], ?_, ?_⟩
  · simp [initMasks, Function.comp_def]
  · intro p full m hm
    simp only [initMasks, List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨q, hq, rfl, rfl, rfl⟩ := hm
    have hqp : 2 ≤ q := ((mem_primes330_iff q).mp hq).2.two_le
    refine ⟨rfl, ?_, ?_⟩
    · intro r hr
      cases r with
      | zero => omega
      | succ d => simp [Nat.testBit_succ]
    · intro r hr
      simp only [greedyOffsets, Finset.mem_singleton, exists_eq_left, Nat.zero_mod]
      cases r with
      | zero => simp
      | succ d => simp [Nat.testBit_succ]

private lemma pigeonhole_mod (s : Finset ℕ) (p : ℕ) (hlt : s.card < p) :
    ∃ r < p, ∀ y ∈ s, y % p ≠ r := by
  have hp : 0 < p := by omega
  have hsub : s.image (· % p) ⊆ Finset.range p := by
    intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨y, _, rfl⟩ := hr
    exact Finset.mem_range.mpr (Nat.mod_lt y hp)
  have hcard : (s.image (· % p)).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le hlt
  obtain ⟨r, hr_mem, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
  intro y hy heq
  exact hr_not (Finset.mem_image.mpr ⟨y, hy, heq⟩)

private lemma ne_fullMask_iff (p m z : ℕ) (hp : 0 < p) (hhi : ∀ r, p ≤ r → m.testBit r = false) :
    ((m ||| (1 <<< (z % p))) != (1 <<< p) - 1) = true ↔
      ∃ r < p, r ≠ z % p ∧ m.testBit r = false := by
  rw [bne_iff_ne]
  have hzlt : z % p < p := Nat.mod_lt z hp
  constructor
  · intro hne
    by_contra hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro r
    rw [testBit_or_one_shiftLeft, testBit_fullMask]
    by_cases hrp : r < p
    · rw [decide_eq_true hrp]
      by_cases heq : r = z % p
      · simp [heq]
      · simp only [heq, decide_false, Bool.or_false]
        cases hb : m.testBit r
        · exfalso; exact hall ⟨r, hrp, heq, hb⟩
        · rfl
    · rw [decide_eq_false hrp, hhi r (by omega)]
      have hnez : r ≠ z % p := by omega
      simp [hnez]
  · rintro ⟨r, hrp, hnez, htb⟩ heq
    have hbit := congrArg (fun a => a.testBit r) heq
    rw [testBit_or_one_shiftLeft, testBit_fullMask, htb, decide_eq_false hnez,
      decide_eq_true hrp] at hbit
    simp at hbit

private lemma stateInv_step {n last x : ℕ} {masks : List (ℕ × ℕ × ℕ)}
    (hn : n + 2 ≤ 330) (hinv : StateInv n last masks)
    (hfind : findNext masks 30 (last + 1) = some x) :
    StateInv (n + 1) x (updateMasks masks x) := by
  obtain ⟨hcard, hlast_mem, hlast_le, hfst, hbits⟩ := hinv
  obtain ⟨hgt, hx_adm, hprev_bad⟩ := findNext_spec masks 30 (last + 1) x hfind
  have hx_gt_all : ∀ y ∈ greedyOffsets n, y < x := fun y hy => lt_of_le_of_lt (hlast_le y hy) hgt
  have hx_isAdm : IsAdmissible (insert x (greedyOffsets n)) := by
    intro p hp
    by_cases hp330 : p ≤ 330
    · have hp_mem : p ∈ masks.map Prod.fst := by
        rw [hfst, mem_primes330_iff]; exact ⟨hp330, hp⟩
      rw [List.mem_map] at hp_mem
      obtain ⟨⟨p', full, m⟩, hpm, rfl⟩ := hp_mem
      obtain ⟨hfull, hhi, htb_iff⟩ := hbits p' full m hpm
      have hne : ((m ||| (1 <<< (x % p'))) != (1 <<< p') - 1) = true := by
        have := List.all_eq_true.mp hx_adm (p', full, m) hpm
        rwa [← hfull]
      obtain ⟨r, hrp, hrne, htb⟩ := (ne_fullMask_iff p' m x hp.pos hhi).mp hne
      refine ⟨r, hrp, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hrne.symm
      · intro heq
        have htr : m.testBit r = true := (htb_iff r hrp).mpr ⟨y, hy', heq⟩
        rw [htb] at htr; exact Bool.false_ne_true htr
    · apply pigeonhole_mod
      have hci : (insert x (greedyOffsets n)).card ≤ (greedyOffsets n).card + 1 :=
        Finset.card_insert_le _ _
      omega
  have hex : ∃ z : ℕ, (∀ y ∈ greedyOffsets n, y < z) ∧ IsAdmissible (insert z (greedyOffsets n)) :=
    ⟨x, hx_gt_all, hx_isAdm⟩
  have hnext_eq : nextOffset (greedyOffsets n) = x := by
    unfold nextOffset
    rw [dif_pos hex]
    classical
    refine le_antisymm (Nat.find_min' hex ⟨hx_gt_all, hx_isAdm⟩) ?_
    by_contra hlt
    have hlt' : Nat.find hex < x := Nat.lt_of_not_ge hlt
    set z := Nat.find hex
    have hz_spec : (∀ y ∈ greedyOffsets n, y < z) ∧ IsAdmissible (insert z (greedyOffsets n)) :=
      Nat.find_spec hex
    have hz_gt : last + 1 ≤ z := by
      have := hz_spec.1 last hlast_mem; omega
    have hbad : isAdmMasks masks z = false := hprev_bad z hz_gt hlt'
    have hnot : ¬ isAdmMasks masks z = true := by rw [hbad]; decide
    rw [isAdmMasks, List.all_eq_true] at hnot
    push Not at hnot
    obtain ⟨⟨p, full, m⟩, hpm, hno⟩ := hnot
    obtain ⟨hfull, hhi, htb_iff⟩ := hbits p full m hpm
    have hp_prime : p.Prime := by
      have : p ∈ primes330 := hfst ▸ List.mem_map.mpr ⟨(p, full, m), hpm, rfl⟩
      exact ((mem_primes330_iff p).mp this).2
    obtain ⟨r, hrp, hr_miss⟩ := hz_spec.2 p hp_prime
    have htb_false : m.testBit r = false := by
      cases hb : m.testBit r
      · rfl
      · exfalso
        obtain ⟨y, hy, heq⟩ := (htb_iff r hrp).mp hb
        exact hr_miss y (Finset.mem_insert_of_mem hy) heq
    have hne : r ≠ z % p := (hr_miss z (Finset.mem_insert_self z _)).symm
    have htrue : ((m ||| (1 <<< (z % p))) != full) = true := by
      rw [hfull]
      exact (ne_fullMask_iff p m z hp_prime.pos hhi).mpr ⟨r, hrp, hne, htb_false⟩
    exact hno htrue
  have hgo : greedyOffsets (n + 1) = insert x (greedyOffsets n) := by
    simp only [greedyOffsets, hnext_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hgo]
    exact le_trans (Finset.card_insert_le _ _) (by omega)
  · rw [hgo]; exact Finset.mem_insert_self _ _
  · intro y hy
    rw [hgo] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_refl _
    · exact le_of_lt (hx_gt_all y hy')
  · simp [updateMasks, Function.comp_def, ← hfst]
  · intro p full m' hpm'
    simp only [updateMasks, List.mem_map] at hpm'
    obtain ⟨⟨p0, full0, m0⟩, hpm0, heq⟩ := hpm'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hfull, hhi, htb_iff⟩ := hbits p0 full0 m0 hpm0
    have hp_prime : p0.Prime := by
      have : p0 ∈ primes330 := hfst ▸ List.mem_map.mpr ⟨(p0, full0, m0), hpm0, rfl⟩
      exact ((mem_primes330_iff p0).mp this).2
    have hmodlt : x % p0 < p0 := Nat.mod_lt x hp_prime.pos
    refine ⟨hfull, ?_, ?_⟩
    · intro r hr
      rw [testBit_or_one_shiftLeft, hhi r hr]
      have : r ≠ x % p0 := by omega
      simp [this]
    · intro r hrp
      rw [testBit_or_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq, htb_iff r hrp, hgo]
      constructor
      · rintro (⟨y, hy, hyr⟩ | hrx)
        · exact ⟨y, Finset.mem_insert_of_mem hy, hyr⟩
        · exact ⟨x, Finset.mem_insert_self _ _, hrx.symm⟩
      · rintro ⟨y, hy, hyr⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Or.inr hyr.symm
        · exact Or.inl ⟨y, hy', hyr⟩

private lemma runSteps_inv :
    ∀ k n last masks last' masks',
      n + k ≤ 329 →
      StateInv n last masks →
      runSteps k last masks = some (last', masks') →
      StateInv (n + k) last' masks'
  | 0, n, last, masks, last', masks', _, hinv, h => by
    simp only [runSteps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hinv
  | k + 1, n, last, masks, last', masks', hnk, hinv, h => by
    unfold runSteps at h
    cases hf : findNext masks 30 (last + 1) with
    | none => rw [hf] at h; nomatch h
    | some x =>
      rw [hf] at h
      have hinv1 := stateInv_step (by omega) hinv hf
      have := runSteps_inv k (n + 1) x (updateMasks masks x) last' masks' (by omega) hinv1 h
      rwa [show n + 1 + k = n + (k + 1) by omega] at this

theorem OMA.solution : OMA.R_oeis_a274260_R1.H1 := by
  have hrun := runAndCheck_eq_true
  unfold runAndCheck at hrun
  cases hrs : runSteps 329 0 initMasks with
  | none => rw [hrs] at hrun; nomatch hrun
  | some res =>
    rcases res with ⟨last, masks⟩
    rw [hrs] at hrun
    have hinv : StateInv 329 last masks := by
      simpa using runSteps_inv 329 0 0 initMasks last masks (by omega) stateInv_zero hrs
    intro p hp hp100
    have hp_mem : p ∈ masks.map Prod.fst := by
      rw [hinv.2.2.2.1, mem_primes330_iff]; exact ⟨by omega, hp⟩
    rw [List.mem_map] at hp_mem
    obtain ⟨⟨p', full, m⟩, hpm, rfl⟩ := hp_mem
    obtain ⟨hfull, _, htb_iff⟩ := hinv.2.2.2.2 p' full m hpm
    have hsat : isSatMask p' full m = true := by
      have hall := List.all_eq_true.mp hrun (p', full, m) hpm
      simpa [hp100] using hall
    unfold isSatMask at hsat
    cases hfm : findMissing m p' with
    | none => rw [hfm] at hsat; nomatch hsat
    | some r =>
      rw [hfm] at hsat
      rw [beq_iff_eq, hfull] at hsat
      refine ⟨329, r, findMissing_lt m p' r hfm, ?_⟩
      intro r' hr' hne
      have hbit := congrArg (fun a => a.testBit r') hsat
      rw [testBit_or_one_shiftLeft, testBit_fullMask, decide_eq_false hne, Bool.or_false,
        decide_eq_true hr'] at hbit
      exact (htb_iff r' hr').mp hbit
