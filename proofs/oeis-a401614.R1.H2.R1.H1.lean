import OMAReductions.R_oeis_a401614_R1_H2_R1
import Mathlib

-- Step oeis-a401614.R1.H2.R1.H1: Explicit valid skylines of total height at most 4k-14 for each k from 9 to 60, checked by a kernel-evaluated visibility counter
-- Credit: @jacobtop-tcg

namespace OMA.QC401614

def allB (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun m r => p m && r) n

def cntB (p : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun m r => r + cond (p m) 1 0) n

def sumN (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun m r => r + f m) n

def blk (f : ℕ → ℕ) (i j : ℕ) : Bool :=
  allB (fun s => decide (f (i + 1 + s) * (j - i) ≤ f i * (j - i - 1 - s) + f j * (s + 1))) (j - i - 1)

def seesN (f : ℕ → ℕ) (i j : ℕ) : Bool :=
  (decide (i < j) && blk f i j) || (decide (j < i) && blk f j i)

def chk (f : ℕ → ℕ) (k : ℕ) : Bool :=
  allB (fun i => decide (cntB (fun j => seesN f i j) k = f i)) k

def dig (N i : ℕ) : ℕ := N / 64 ^ i % 64

def ok (N k : ℕ) : Bool := chk (dig N) k && decide (sumN (dig N) k + 14 ≤ 4 * k)

lemma allB_true (p : ℕ → Bool) (n : ℕ) : allB p n = true ↔ ∀ m, m < n → p m = true := by
  induction n with
  | zero => exact ⟨fun _ m hm => absurd hm (Nat.not_lt_zero m), fun _ => rfl⟩
  | succ n ih =>
    have hs : allB p (n + 1) = (p n && allB p n) := rfl
    rw [hs, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases Nat.lt_or_ge m n with h | h
      · exact h2 m h
      · have hmn : m = n := by omega
        rw [hmn]; exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun m hm => h m (Nat.lt_succ_of_lt hm)⟩

lemma cntB_eq (p : ℕ → Bool) (n : ℕ) : cntB p n = Nat.count (fun j => p j = true) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : cntB p (n + 1) = cntB p n + cond (p n) 1 0 := rfl
    rw [hs, ih, Nat.count_succ]
    cases p n <;> simp

lemma sumN_eq (f : ℕ → ℕ) (k : ℕ) : (∑ i : Fin k, f i.1) = sumN f k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hs : sumN f (n + 1) = sumN f n + f n := rfl
    rw [Fin.sum_univ_castSucc, hs, ← ih]
    rfl

lemma blk_iff (f : ℕ → ℕ) (i j : ℕ) (hij : i < j) :
    blk f i j = true ↔ ∀ t, i < t → t < j → f t * (j - i) ≤ f i * (j - t) + f j * (t - i) := by
  unfold blk
  rw [allB_true]
  constructor
  · intro h t h1 h2
    have h3 := h (t - i - 1) (by omega)
    simp only [decide_eq_true_eq] at h3
    have e1 : i + 1 + (t - i - 1) = t := by omega
    have e2 : j - i - 1 - (t - i - 1) = j - t := by omega
    have e3 : t - i - 1 + 1 = t - i := by omega
    rw [e1, e2, e3] at h3
    exact h3
  · intro h s hs
    simp only [decide_eq_true_eq]
    have h3 := h (i + 1 + s) (by omega) (by omega)
    have e2 : j - (i + 1 + s) = j - i - 1 - s := by omega
    have e3 : i + 1 + s - i = s + 1 := by omega
    rw [e2, e3] at h3
    exact h3

lemma absk (a b : ℕ) (hab : a ≤ b) : |(b : ℤ) - (a : ℤ)| = ((b - a : ℕ) : ℤ) := by
  rw [abs_of_nonneg (by omega)]
  omega

lemma absk2 (a b : ℕ) (hab : a ≤ b) : |(a : ℤ) - (b : ℤ)| = ((b - a : ℕ) : ℤ) := by
  rw [abs_sub_comm]
  exact absk a b hab

lemma sees_iff (f : ℕ → ℕ) (k i j : ℕ) (hi : i < k) (hj : j < k) :
    OMA.S_oeis_a401614.Sees (fun x : Fin k => f x.1) ⟨i, hi⟩ ⟨j, hj⟩ ↔ seesN f i j = true := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have hs : seesN f i j = blk f i j := by
      unfold seesN
      simp [h, Nat.lt_asymm h]
    rw [hs, blk_iff f i j h]
    constructor
    · rintro ⟨_, hall⟩ t h1 h2
      have h3 := hall ⟨t, by omega⟩ (Or.inl ⟨Fin.mk_lt_mk.2 h1, Fin.mk_lt_mk.2 h2⟩)
      have h4 : (f t : ℤ) * |(j : ℤ) - (i : ℤ)| ≤ (f i : ℤ) * |(j : ℤ) - (t : ℤ)| + (f j : ℤ) * |(t : ℤ) - (i : ℤ)| := h3
      rw [absk i j (by omega), absk t j (by omega), absk i t (by omega)] at h4
      exact_mod_cast h4
    · intro hall
      refine ⟨fun he => by have := Fin.mk.inj he; omega, ?_⟩
      rintro ⟨t, ht⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h1' : i < t := Fin.mk_lt_mk.1 h1
        have h2' : t < j := Fin.mk_lt_mk.1 h2
        show (f t : ℤ) * |(j : ℤ) - (i : ℤ)| ≤ (f i : ℤ) * |(j : ℤ) - (t : ℤ)| + (f j : ℤ) * |(t : ℤ) - (i : ℤ)|
        rw [absk i j (by omega), absk t j (by omega), absk i t (by omega)]
        exact_mod_cast hall t h1' h2'
      · have h1' : j < t := Fin.mk_lt_mk.1 h1
        have h2' : t < i := Fin.mk_lt_mk.1 h2
        omega
  · subst h
    constructor
    · intro hh
      exact absurd rfl hh.1
    · intro hh
      have hs : seesN f i i = false := by
        unfold seesN
        simp
      rw [hs] at hh
      exact absurd hh (by decide)
  · have hs : seesN f i j = blk f j i := by
      unfold seesN
      simp [h, Nat.lt_asymm h]
    rw [hs, blk_iff f j i h]
    constructor
    · rintro ⟨_, hall⟩ t h1 h2
      have h3 := hall ⟨t, by omega⟩ (Or.inr ⟨Fin.mk_lt_mk.2 h1, Fin.mk_lt_mk.2 h2⟩)
      have h4 : (f t : ℤ) * |(j : ℤ) - (i : ℤ)| ≤ (f i : ℤ) * |(j : ℤ) - (t : ℤ)| + (f j : ℤ) * |(t : ℤ) - (i : ℤ)| := h3
      rw [absk2 j i (by omega), absk2 j t (by omega), absk2 t i (by omega), add_comm] at h4
      exact_mod_cast h4
    · intro hall
      refine ⟨fun he => by have := Fin.mk.inj he; omega, ?_⟩
      rintro ⟨t, ht⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h1' : i < t := Fin.mk_lt_mk.1 h1
        have h2' : t < j := Fin.mk_lt_mk.1 h2
        omega
      · have h1' : j < t := Fin.mk_lt_mk.1 h1
        have h2' : t < i := Fin.mk_lt_mk.1 h2
        show (f t : ℤ) * |(j : ℤ) - (i : ℤ)| ≤ (f i : ℤ) * |(j : ℤ) - (t : ℤ)| + (f j : ℤ) * |(t : ℤ) - (i : ℤ)|
        rw [absk2 j i (by omega), absk2 j t (by omega), absk2 t i (by omega), add_comm]
        exact_mod_cast hall t h1' h2'

lemma card_cnt (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    Nat.card {m : ℕ // m < k ∧ p m} = Nat.count p k := by
  rw [Nat.count_eq_card_filter_range]
  letI : Fintype {m : ℕ // m < k ∧ p m} :=
    Fintype.subtype ((Finset.range k).filter p) (by intro x; simp)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (by intro x; simp)

lemma valid_of_chk (f : ℕ → ℕ) (k : ℕ) (h : chk f k = true) :
    OMA.S_oeis_a401614.Valid (fun x : Fin k => f x.1) := by
  intro i
  unfold chk at h
  have hc := (allB_true _ k).1 h i.1 i.2
  simp only [decide_eq_true_eq] at hc
  rw [cntB_eq] at hc
  change Nat.card _ = f i.1
  have e2 : Nat.card {j : Fin k // OMA.S_oeis_a401614.Sees (fun x : Fin k => f x.1) i j} =
      Nat.card {m : ℕ // m < k ∧ seesN f i.1 m = true} :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, (sees_iff f k i.1 x.1.1 i.2 x.1.2).1 x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, (sees_iff f k i.1 y.1 i.2 y.2.1).2 y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hc, e2]
  exact card_cnt (fun j => seesN f i.1 j = true) k

lemma ex_of (N k : ℕ) (h : ok N k = true) :
    ∃ h : Fin k → ℕ, OMA.S_oeis_a401614.Valid h ∧ (∑ i, h i) ≤ 4 * k - 14 := by
  unfold ok at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun x => dig N x.1, valid_of_chk _ k h.1, ?_⟩
  rw [sumN_eq]
  omega

end OMA.QC401614

theorem OMA.solution : OMA.R_oeis_a401614_R1_H2_R1.H1 := by
  show ∀ (k : ℕ), 9 ≤ k → k ≤ 60 → ∃ h : Fin k → ℕ, OMA.S_oeis_a401614.Valid h ∧ (∑ i, h i) ≤ 4 * k - 14
  intro k h1 h2
  interval_cases k
  · exact OMA.QC401614.ex_of 294810884776129 9 (by decide +kernel)
  · exact OMA.QC401614.ex_of 18872159380713665 10 (by decide +kernel)
  · exact OMA.QC401614.ex_of 1207549782090064065 11 (by decide +kernel)
  · exact OMA.QC401614.ex_of 149952438274882805953 12 (by decide +kernel)
  · exact OMA.QC401614.ex_of 5019892878132250943681 13 (by decide +kernel)
  · exact OMA.QC401614.ex_of 614278956144611321716929 14 (by decide +kernel)
  · exact OMA.QC401614.ex_of 20259323524882335410692289 15 (by decide +kernel)
  · exact OMA.QC401614.ex_of 1296592129664763731718971585 16 (by decide +kernel)
  · exact OMA.QC401614.ex_of 84219827113286455047478321345 17 (by decide +kernel)
  · exact OMA.QC401614.ex_of 10305890731492671384889547038913 18 (by decide +kernel)
  · exact OMA.QC401614.ex_of 339895046790832315774032380436673 19 (by decide +kernel)
  · exact OMA.QC401614.ex_of 42207859071128792988407145847595201 20 (by decide +kernel)
  · exact OMA.QC401614.ex_of 1392519732875975071459399109149204673 21 (by decide +kernel)
  · exact OMA.QC401614.ex_of 90430350781584857672227133318635987137 22 (by decide +kernel)
  · exact OMA.QC401614.ex_of 5702492937099850833489833730608993673409 23 (by decide +kernel)
  · exact OMA.QC401614.ex_of 708130368853647074037760867121636524171457 24 (by decide +kernel)
  · exact OMA.QC401614.ex_of 45325788104039590165873422948841356168274113 25 (by decide +kernel)
  · exact OMA.QC401614.ex_of 1494874226008530094365695110670984854057001153 26 (by decide +kernel)
  · exact OMA.QC401614.ex_of 185632127330275885374026120887928505808937296065 27 (by decide +kernel)
  · exact OMA.QC401614.ex_of 6123027125034277409083548325693283658036164174017 28 (by decide +kernel)
  · exact OMA.QC401614.ex_of 766016728613305064828921705297585186055827959849153 29 (by decide +kernel)
  · exact OMA.QC401614.ex_of 49025070630908184516825448298233915298295470647156929 30 (by decide +kernel)
  · exact OMA.QC401614.ex_of 1605465854322826556287021647747766679911077391614877889 31 (by decide +kernel)
  · exact OMA.QC401614.ex_of 199320978991184150145660707596646016334710554061771645121 32 (by decide +kernel)
  · exact OMA.QC401614.ex_of 6575988156481796319548061985707767927345668935070113865921 33 (by decide +kernel)
  · exact OMA.QC401614.ex_of 420771220072691416869308342439839910284146157175230870855873 34 (by decide +kernel)
  · exact OMA.QC401614.ex_of 26935250482841571829200541224416050002209679173330434836930753 35 (by decide +kernel)
  · exact OMA.QC401614.ex_of 3368977200701451829883235015991448360780284376585243639940391105 36 (by decide +kernel)
  · exact OMA.QC401614.ex_of 110326773426579844569956231882219231184658115642767934757599977665 37 (by decide +kernel)
  · exact OMA.QC401614.ex_of 7059343934735880008433393557631434254749516279790440041707654619329 38 (by decide +kernel)
  · exact OMA.QC401614.ex_of 451898489653730144764283551164848817828364039606957786504602588553409 39 (by decide +kernel)
  · exact OMA.QC401614.ex_of 29346326642464096901885354888705821662731292469560216892238651184128193 40 (by decide +kernel)
  · exact OMA.QC401614.ex_of 1850564760195037368055096902545312676538191086446978339649579167484485825 41 (by decide +kernel)
  · exact OMA.QC401614.ex_of 118436138011353762041741252559115986567380300114523022339427351406251876545 42 (by decide +kernel)
  · exact OMA.QC401614.ex_of 7579912832726641160135425944261249019092800426236728415935140242701788913857 43 (by decide +kernel)
  · exact OMA.QC401614.ex_of 941266710520732638256850418371843437420327771259442911017017797896595341320385 44 (by decide +kernel)
  · exact OMA.QC401614.ex_of 31054225980815122994935565014429354623227540675182615344316723184827592256790721 45 (by decide +kernel)
  · exact OMA.QC401614.ex_of 1987470462771736716724036792461213839930686147197510244884622320137027333609758913 46 (by decide +kernel)
  · exact OMA.QC401614.ex_of 127198109617391568055729005983004032394637921586984642298001519375548209867374469313 47 (by decide +kernel)
  · exact OMA.QC401614.ex_of 8138869438004616478168157408236371224132951723148210945114554732391824981079748780225 48 (by decide +kernel)
  · exact OMA.QC401614.ex_of 1010677434632244925139542967698348596983280031101492962631127996433275117664792659370177 49 (by decide +kernel)
  · exact OMA.QC401614.ex_of 33336809188445839939276680938641252355775748728680157415340992738762640537799542948765889 50 (by decide +kernel)
  · exact OMA.QC401614.ex_of 2133555789956282180341253609136086400487572221084062877632041882952553359608254475701330113 51 (by decide +kernel)
  · exact OMA.QC401614.ex_of 264943025424235213654068691877827265709893424197640869463610349544188903236887491709393707201 52 (by decide +kernel)
  · exact OMA.QC401614.ex_of 8869382997229884262530699193193350912093965926065617965233212721545660994414333585139145384129 53 (by decide +kernel)
  · exact OMA.QC401614.ex_of 559298879867183810302655221314898199938259365718194417952969160932811842115716996510058475167937 54 (by decide +kernel)
  · exact OMA.QC401614.ex_of 69453224487675600022551460798822678708823147026260701923627666644479953544345205361899112974524609 55 (by decide +kernel)
  · exact OMA.QC401614.ex_of 4445006367211238401443293491125069621135539126553969364439881042510811748881403412206948568735686849 56 (by decide +kernel)
  · exact OMA.QC401614.ex_of 284480407501519257692370783432004455752674893563439819801978265501153170835664804593034461100752773313 57 (by decide +kernel)
  · exact OMA.QC401614.ex_of 9385563899086671506781972432523741545230910805928689776676884769265273621445954009122661974366787739841 58 (by decide +kernel)
  · exact OMA.QC401614.ex_of 600542565755224047676893525875277492426363597122791951207247037079389221560261831240459178424550852665537 59 (by decide +kernel)
  · exact OMA.QC401614.ex_of 38443271916842128772267362670861939133191051271568861386089899312734223086973260363771688528254801703870657 60 (by decide +kernel)
