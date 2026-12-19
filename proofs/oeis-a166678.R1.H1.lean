import OMAReductions.R_oeis_a166678_R1
import Mathlib

namespace R9A166678

def pmF (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else ((if e % 2 = 1 then b % m else 1 % m) * pmF m f (b * b % m) (e / 2)) % m

theorem pmF_spec (m : Nat) : ∀ f b e, e < 2 ^ f → pmF m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simp at he; omega
    subst this; simp [pmF]
  | succ f ih =>
    intro b e he
    simp only [pmF]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0]
      have he2 : e / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at he; omega
      rw [ih _ _ he2]
      have hsplit : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1; omega
      have hX : (if e % 2 = 1 then b % m else 1 % m) = b ^ (e % 2) % m := by
        by_cases h1 : e % 2 = 1
        · rw [if_pos h1, h1, Nat.pow_one]
        · rw [if_neg h1]
          have : e % 2 = 0 := by omega
          rw [this, Nat.pow_zero]
      rw [hX, hsplit, Nat.mul_mod (b ^ (e % 2)), Nat.pow_mod (b * b)]

def odG (n F : Nat) (M : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun k ih => if n < (2 * (F - 1 - k) + 3) * (2 * (F - 1 - k) + 3) then true
      else (n % (2 * (F - 1 - k) + 3) != 0) && ih) M

theorem odG_succ (n F M : Nat) : odG n F (M + 1) =
    (if n < (2 * (F - 1 - M) + 3) * (2 * (F - 1 - M) + 3) then true
      else (n % (2 * (F - 1 - M) + 3) != 0) && odG n F M) := rfl

theorem odG_spec (n F : Nat) : ∀ M, M ≤ F → odG n F M = true →
    ∀ i, F - M ≤ i → i < F → (2 * i + 3) * (2 * i + 3) ≤ n → ¬ (2 * i + 3) ∣ n := by
  intro M
  induction M with
  | zero => intro _ _ i h1 h2; omega
  | succ M ih =>
    intro hMF h i hi1 hi2 hsq hd
    rw [odG_succ] at h
    by_cases hlt : n < (2 * (F - 1 - M) + 3) * (2 * (F - 1 - M) + 3)
    · have : (2 * (F - 1 - M) + 3) * (2 * (F - 1 - M) + 3) ≤ (2 * i + 3) * (2 * i + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      by_cases hji : i = F - 1 - M
      · subst hji; exact h.1 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih (by omega) h.2 i (by omega) hi2 hsq hd

def isPF (F n : Nat) : Bool := 2 ≤ n && (n == 2 || n % 2 != 0) && odG n F F

theorem isPF_sound (F n : Nat) (h : isPF F n = true) (hb : n < (2 * F + 3) * (2 * F + 3)) :
    2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → ¬ d ∣ n := by
  unfold isPF at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨h2, hodd⟩, hc⟩ := h
  refine ⟨h2, ?_⟩
  -- small divisor
  have key : ∀ e, 2 ≤ e → e * e ≤ n → ¬ e ∣ n := by
    intro e he hen hd
    rcases Nat.mod_two_eq_zero_or_one e with hk | hk
    · -- e even: 2 ∣ n
      have h2n : 2 ∣ n := Nat.dvd_trans ⟨e / 2, by omega⟩ hd
      rcases hodd with hn | hn
      · subst hn
        have := Nat.mul_le_mul he he
        omega
      · exact hn (Nat.mod_eq_zero_of_dvd h2n)
    · -- e odd
      have hkdef : e = 2 * (e / 2) + 1 := by omega
      generalize hkk : e / 2 = k at hkdef
      have hk1 : 1 ≤ k := by omega
      have hlt : k - 1 < F := by
        have : e < 2 * F + 3 := by
          apply Nat.lt_of_not_le
          intro hge
          have := Nat.mul_le_mul hge hge
          omega
        omega
      have he' : 2 * (k - 1) + 3 = e := by omega
      have hsq : (2 * (k - 1) + 3) * (2 * (k - 1) + 3) ≤ n := by rw [he']; exact hen
      have hd' : (2 * (k - 1) + 3) ∣ n := by rw [he']; exact hd
      exact odG_spec n F F (Nat.le_refl F) hc (k - 1) (by omega) hlt hsq hd'
  intro d hd2 hdn hd
  obtain ⟨c, hc'⟩ := hd
  have hc2 : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · exfalso
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl
      · rw [Nat.mul_zero] at hc'; omega
      · rw [Nat.mul_one] at hc'; omega
    · exact h
  rcases Nat.le_total d c with hdc | hdc
  · exact key d hd2 (by rw [hc']; exact Nat.mul_le_mul_left d hdc) ⟨c, hc'⟩
  · exact key c hc2 (by rw [hc']; exact Nat.mul_le_mul_right c hdc) ⟨d, by rw [hc']; exact Nat.mul_comm d c⟩

def prodL : List Nat → Nat
  | [] => 1
  | q :: fs => q * prodL fs

def pOf (e : Nat × List Nat) : Nat := prodL e.2 + 1

def okEntry (known : List Nat) (e : Nat × List Nat) : Bool :=
  decide (1 < pOf e) && decide (pOf e < 2 ^ 256) &&
  e.2.all (fun q => decide (q < pOf e) &&
    ((decide (q < 1006009) && isPF 500 q) || known.contains q)) &&
  (pmF (pOf e) 256 e.1 (pOf e - 1) == 1) &&
  e.2.all (fun q => pmF (pOf e) 256 e.1 ((pOf e - 1) / q) != 1)

theorem okEntry_facts (known : List Nat) (e : Nat × List Nat)
    (h : okEntry known e = true) :
    1 < pOf e ∧ pOf e < 2 ^ 256 ∧ prodL e.2 = pOf e - 1 ∧
    (∀ q ∈ e.2, q < pOf e ∧ ((q < 1006009 ∧ isPF 500 q = true) ∨ q ∈ known)) ∧
    pmF (pOf e) 256 e.1 (pOf e - 1) = 1 ∧
    (∀ q ∈ e.2, pmF (pOf e) 256 e.1 ((pOf e - 1) / q) ≠ 1) := by
  unfold okEntry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, h6⟩
  unfold pOf
  omega


def certs0 : List (Nat × List Nat) := [
(2,[2]),
(3,[2,3]),
(2,[2,5]),
(3,[2,3,5]),
(2,[2,2,3,3]),
(6,[2,2,2,5]),
(2,[2,3,5,7]),
(3,[2,3,37]),
(2,[2,113]),
(6,[2,2,3,19]),
(3,[2,3,5,7,11]),
(2,[2,2,11,53]),
(2,[2,7,167]),
(7,[2,2,3,3,5,13]),
(3,[2,3,17,23]),
(5,[2,83,181]),
(2,[2,7,19,113]),
(13,[2,5,31,97]),
(3,[2,2,2,3761]),
(21,[2,3,5,17,59]),
(10,[2,2,2,2,3,3,11,19]),
(11,[2,2,2,2,2,2,3,2659]),
(41,[2,5,5,10211]),
(5,[2,2,2,3,3,7,1013]),
(3,[2,2,2,19,3359]),
(2,[2,2,5,7,7,521]),
(3,[2,3,43,1979]),
(6,[2,2,3,3,13,1091]),
(2,[2,3,3,7,71,113]),
(5,[2,2,2,3,3,17,983])
]

def certs1 : List (Nat × List Nat) := [
(3,[2,2,2,5,31,1033]),
(5,[2,3,17,14293]),
(2,[2,11,69763]),
(2,[2,3,3,3,29363]),
(3,[2,2,2,5,17,2357]),
(2,[2,2,5,80831]),
(2,[2,11,73483]),
(5,[2,37,23459]),
(13,[2,3,3,53,1913]),
(10,[2,2,2,2,2,3,21521]),
(5,[2,2,2,2,3,7,7,13,71]),
(19,[2,2,2,3,7,59,229]),
(6,[2,2,3,5,5,7621]),
(2,[2,2,499,1171]),
(12,[2,3,5,7,11383]),
(13,[2,2,2,3,23,23,191]),
(5,[2,13,101,991]),
(5,[2,2,2,3,3,7,5309]),
(2,[2,5,83,3251]),
(2,[2,2,3,47,4909]),
(7,[2,2,2,3,3,5,8081]),
(3,[2,3,3,3,58943]),
(2,[2,3,5,23,59,79]),
(3,[2,2,2,2,2,2,2,17,1483]),
(3,[2,2,2,5,61,1459]),
(3,[2,2,2,19,23603]),
(2,[2,419,4507]),
(2,[2,431,4483]),
(3,[2,2,2,23,22453]),
(10,[2,3,31,41,547])
]

def certs2 : List (Nat × List Nat) := [
(2,[2,2,3,3,3,19,2089]),
(3,[2,2,2,539141]),
(2,[2,23,106207]),
(2,[2,3,5,5,32971]),
(17,[2,163,15173]),
(2,[2,2,23,227,277]),
(42,[2,2,2,2,2,2,2,3,5,11,313]),
(19,[2,5,5,141803]),
(6,[2,3,5,19,23,557]),
(2,[2,2,3,3,7,101,311]),
(3,[2,2,2,2,536281]),
(2,[2,2,3,11,13,5261]),
(2,[2,2,3,433,1831]),
(11,[2,7,7,29,31,109]),
(5,[2,2,2,2,2,2,2,11,83,83]),
(3,[2,3,1616621]),
(2,[2,5,619,1567]),
(2,[2,2,3,3,7,61,631]),
(2,[2,2,2424937]),
(2,[2,3,1616627]),
(17,[2,2,2,3,3,13,43,241]),
(2,[2,2,37,65539]),
(3,[2,3,3,31,17467]),
(7,[2,7,839,883]),
(2,[2,5,23,51683]),
(5,[2,2,3,3,17,101,211]),
(5,[2,7090151]),
(2,[2,1049,7489]),
(23,[2,2,2,3,5,5,7,17,223]),
(5,[2,3,17,337,599])
]

def certs3 : List (Nat × List Nat) := [
(5,[2,2,2,2,3,464777]),
(2,[2,11,269,4079]),
(13,[2,5,5,5,5,21011]),
(3,[2,2,2,2,5,341687]),
(2,[2,5,5,572321]),
(2,[2,2,79,95083]),
(2,[2,3673,4253]),
(3,[2,2,2,2,2,2,5,98369]),
(5,[2,3,3,89,20123]),
(5,[2,2,3,2909161]),
(2,[2,3,17,17,41,523]),
(2,[2,2,9746587]),
(19,[2,2,2,2,2,2,2,3,5,5,4229]),
(2,[2,2,491,21713]),
(6,[2,3,7,13,31,47,59]),
(7,[2,2,3,3,5,23,11903]),
(2,[2,2,3,73,181,367]),
(5,[2,2,2,2,3,31,41539]),
(2,[2,31478081]),
(29,[2,5,61,106411]),
(6,[2,3,3,3,1203193]),
(6,[2,2,3,53,111533]),
(6,[2,2,3,5,5,227,1117]),
(7,[2,3,3,3,3,5,7,14831]),
(7,[2,5,7,19,67807]),
(2,[2,2,317,77687]),
(7,[2,2,5,19,332207]),
(2,[2,5,5,11,17,13691]),
(6,[2,5,13042333]),
(2,[2,2,5,61,114659])
]

def certs4 : List (Nat × List Nat) := [
(2,[2,2,3,11887091]),
(2,[2,3,28616051]),
(5,[2,90183311]),
(2,[2,2,46935799]),
(2,[2,3,5,41,263,653]),
(2,[2,3,37,263,3821]),
(2,[2,2,23,109,22247]),
(5,[2,13,8580497]),
(5,[2,2,2,3,3,11,281683]),
(6,[2,2,3,13,733,1951]),
(2,[2,5,22309297]),
(2,[2,3,37182163]),
(3,[2,2,2,5,5,5,13,131,131]),
(3,[2,3,3,3,4131353]),
(7,[2,2,2,3,3,3227009]),
(2,[2,2,70934989]),
(19,[2,2,2,2,2,2,2,2,2,3,5,39791]),
(2,[2,3,3,31,463,1237]),
(3,[2,3,7,79,101,971]),
(13,[2,2,3,5,5,467,2521]),
(3,[2,3,13,4946399]),
(3,[2,2,5,1193,20113]),
(5,[2,3,3,7,11,31,12071]),
(2,[2,2,5,27334961]),
(3,[2,2,2,7,43,231359]),
(2,[2,3,2207,46549]),
(3,[2,2,2,2,2,2,2,2,2,67,19979]),
(2,[2,2,3,58190053]),
(3,[2,2,2,97,982343]),
(5,[2,193,557,4243])
]

def certs5 : List (Nat × List Nat) := [
(2,[2,479896181]),
(10,[2,2,7,40598401]),
(29,[2,43,43,342131]),
(2,[2,2,325399579]),
(3,[2,2,2,5,71,500471]),
(7,[2,2,2,3,61,199,6653]),
(3,[2,2,2,2,2,2,41,851573]),
(5,[2,2,2,2,3,3,137,130337]),
(3,[2,2,5,5,17,41,46411]),
(6,[2,3,546699221]),
(11,[2,5,385819123]),
(3,[2,3,31,32237047]),
(2,[2,5,5,17,89,84221]),
(3,[2,3,3,3,5,2677,8951]),
(11,[2,11,41,883,8123]),
(3,[2,3,3,6607,54401]),
(2,[2,5,5197,124489]),
(15,[2,2,3,17,131,242093]),
(6,[2,2,3,3,5,59,609199]),
(2,[2,3234846701]),
(3,[2,2,2,2,173,2337317]),
(2,[2,2,7,17,1759,7727]),
(6,[2,2,3,5,5,5,4313129]),
(3,[2,3,17,23,3216091]),
(17,[2,2,2,2,2,3,43,2066017]),
(6,[2,3,311,4885523]),
(2,[2,2,5101,597559]),
(5,[2,17,41,43,256721]),
(2,[2,2,5,109,971,7933]),
(3,[2,3,3,3,3,3,3,953,12143])
]

def certs6 : List (Nat × List Nat) := [
(5,[2,11,811,946411]),
(2,[2,2,3,3,5,5,5,4171423]),
(7,[2,2,2,2,2,2,2,2,2,2,3,17,157,2309]),
(11,[2,797,2251,7717]),
(13,[2,5,29,53,1825003]),
(5,[2,11,59,167,156421]),
(3,[2,3,3,3,3,5,5,61,141937]),
(10,[2,2,2,2,3,307,2675737]),
(5,[2,15149,1457887]),
(5,[2,2,2,2,3,3,53,59,99277]),
(7,[2,2,2,2,3,3,83,193,20341]),
(5,[2,2,2,2,3,3,23,14180303]),
(5,[2,2,2,3,9497,218657]),
(7,[2,27689321399]),
(5,[2,43,685359617]),
(7,[2,5,43,61,2286301]),
(7,[2,5,19,79,199,21013]),
(10,[2,5,5,7,499,509,709]),
(5,[2,131,305594881]),
(3,[2,3,43,319583899]),
(2,[2,193,373,696497]),
(3,[2,2,2,89,9151,15391]),
(2,[2,1669,30046229]),
(3,[2,3,18931878913]),
(3,[2,3,17,1136755229]),
(2,[2,2,3,2719,3776867]),
(5,[2,3,7,7,13,727,48883]),
(6,[2,3,5,67,84091771]),
(34,[2,3,5,7,11,13,17,19,23,29,31]),
(2,[2,2,3,11,311,4885523])
]

def certs7 : List (Nat × List Nat) := [
(2,[2,2,509,98507117]),
(2,[2,11,9116385919]),
(3,[2,3,143779,232487]),
(5,[2,7,6599,2170897]),
(3,[2,2,5,13,9007,85643]),
(13,[2,2,2,3,3,5,557112473]),
(5,[2,3,13,2571288337]),
(3,[2,3,19,3823,460189]),
(2,[2,100280245193]),
(2,[2,7,41,518642587]),
(2,[2,3,3,3,3,1938258409]),
(3,[2,2,2,2,5,587,1367,4937]),
(2,[2,2,3,23,223,1171,5009]),
(5,[2,17,17,23,34909933]),
(2,[2,2,135826010503]),
(2,[2,3,5,14249,1735967]),
(2,[2,2,3,11,52121,132403]),
(5,[2,2,3,3,28050296111]),
(2,[2,231379,2698331]),
(3,[2,2,2,2,2,2,7,223,1439,12473]),
(2,[2,2,3,3,59969675231]),
(2,[2,3,3,139,337,2602367]),
(2,[2,3,3,123231616477]),
(2,[2,3,13,33906754487]),
(13,[2,2,3,7,11,23,126238661]),
(2,[2,3,3,3,7,193,38986349]),
(2,[2,2,421,571,3182923]),
(2,[2,3,313,4597,760891]),
(3,[2,3,3,5,82452645943]),
(19,[2,5,742073813491])
]

def certs8 : List (Nat × List Nat) := [
(5,[2,2,2,2,2,2,2,3,17,1136755229]),
(10,[2,2,2,3,7,44171060327]),
(2,[2,2,5,13,1559,2707,6763]),
(7,[2,37,100280245067]),
(3,[2,3,13,113,271,1307,2377]),
(3,[2,2,2,2,2,2,115949033359]),
(5,[2,83,44703241777]),
(3,[2,3,19,43,229,6610561]),
(3,[2,2,2,7,17,24953,312383]),
(2,[2,67,55378642799]),
(2,[2,2,199831,9513877]),
(2,[2,5,337,22013,104849]),
(2,[2,2,3,5,5,13,107,797,25411]),
(7,[2,2,2,2,3,5,49838052697]),
(3,[2,2,2,2,5,7,11,389,5784869]),
(2,[2,337,487,3271,13421]),
(3,[2,3,79,39429660433]),
(15,[2,3,15289,283739957]),
(17,[2,5,5,89,967,7915573]),
(2,[2,2,3,3,3,229,1421337641]),
(3,[2,2,2,2,2,2,2,2,11,15388370183]),
(6,[2,3,8451396209101]),
(5,[2,3,31,19861,20590027]),
(2,[2,3,5,5,17,53,127,907,7039]),
(21,[2,2,2,3,13,29,12192593837]),
(2,[2,3,3,3,7,19,59,97,1223,2699]),
(17,[2,5,233,62765620871]),
(2,[2,7,7,7,305023,821297]),
(2,[2,7,14409678069659]),
(2,[2,3,19,1793141629889])
]

def certs9 : List (Nat × List Nat) := [
(6,[2,2,2,2,5,7,543304042013]),
(2,[2,2,599,2017,62956163]),
(13,[2,2,2,2,2,2,3,5,316927357841]),
(3,[2,2,2,5,5,19,80065858823]),
(6,[2,2,3,3,5,7,7,457,6703,11261]),
(5,[2,2,2,3,37,181,25717,73607]),
(11,[2,167,910928932717]),
(11,[2,2,2,3,5,39023,64972423]),
(3,[2,3,50708377254607]),
(2,[2,2,13,17,268693,1280921]),
(6,[2,7,73,297700844939]),
(2,[2,2,3,29,13469,64910711]),
(2,[2,2,76062565881943]),
(6,[2,2,3,3,3,3,47,193,142645093]),
(7,[2,3,5,5,5,5,11,16872382783]),
(2,[2,2,5,5,11,2477,353192101]),
(10,[2,3,5,317,169024459711]),
(23,[2,5,997,1009,171696307]),
(2,[2,13,811,100294312403]),
(2,[2,2,3559961,187743197]),
(2,[2,97,4027,3858191231]),
(7,[2,3,3,3,5,37,464092649303]),
(17,[2,3864347,698280637]),
(7,[2,3014165600923979]),
(13,[2,2,2,2,3,7,35152522537213]),
(2,[2,2,23,23,2297,34487,78049]),
(10,[2,2,2,2,3,3,11,3581,29947,77017]),
(2,[2,2,5,5,7,18689659045243]),
(2,[2,2,3,13,89,107,18059,487649]),
(5,[2,3,983,2218169096587])
]

def certs10 : List (Nat × List Nat) := [
(2,[2,37,3587657,49278421]),
(3,[2,2,2,2,2,2,204418145807347]),
(2,[2,3,5,691,3499,180366623]),
(5,[2,29,29,7778098294691]),
(2,[2,2,3583,57331,15922201]),
(2,[2,2,3,5,5,163,1033,3307,78317]),
(5,[2,2,2,3,3,24083,7544949487]),
(2,[2,57587,113591273479]),
(5,[2,2,2,13,17,701,27143,388903]),
(17,[2,5,101,211,397,8219,26431]),
(7,[2,3,5,31,809,1033,24139523]),
(19,[2,5,13,47,7604670219149]),
(2,[2,5,5,962342517594701]),
(3,[2,2,2,2,4636285566536971]),
(2,[2,2,5,19,101,2644726849987]),
(5,[2,2,3,71,173,479,5563,476863]),
(2,[2,3,5,1010899,8528518177]),
(2,[2,73,42391,163193,436027]),
(2,[2,2,89,1727218490417111]),
(3,[2,3,31242539,3280195327]),
(11,[2,3,5,67819,429509,703643]),
(2,[2,3,3,5,5,1103,169649,7302271]),
(5,[2,1789,171852929734067]),
(2,[2,2,6143,118463,211238971]),
(7,[2,2,2,2,2,2,2,2,2,2,2,3,3,131,59407,4286629]),
(2,[2,3,17,6028331201847959]),
(2,[2,2,11,19,11257,70141,931529]),
(3,[2,2,2,2,2,2,5,43,709,63027866651]),
(2,[2,2,13,17,317,2194248192859]),
(19,[2,5,23,2673433837341269])
]

def certs11 : List (Nat × List Nat) := [
(5,[2,2,2,3,127,201735492975227]),
(3,[2,2,5,5,7,97,193,46921316977]),
(2,[2,5,13,1663,2844210104947]),
(3,[2,2,2,4945651,16792415741]),
(2,[2,2,13,18761194065853831]),
(2,[2,3,5,48117125879735051]),
(5,[2,2,3,3,1697,34061897954951]),
(2,[2,3,11,751,109581697390651]),
(11,[2,2,2,2,3,3,74180569064591537]),
(11,[2,5,179,631,2897,5996090743]),
(2,[2,2,29,61,67,10789,6371318651]),
(2,[2,3,5431526412865007467]),
(7,[2,37,440394033475541147]),
(3,[2,3,3,3,3,13,113,613,80687,2768677]),
(5,[2,43,27337,13861934492561]),
(3,[2,3,5,61,2711,6568898310907]),
(11,[2,3,3,19,42644333,2234527553]),
(3,[2,2,2,7,17,31991,103171,10371719]),
(2,[2,5,7,7,59,8623,57593,2269849]),
(5,[2,3,3,7,258644114898333691]),
(3,[2,3,29,187294014236724397]),
(2,[2,2,3,7,7,1279,43333650435329]),
(2,[2,7,131543,138239,128010851]),
(19,[2,5,23,67,2114805871329659]),
(2,[2,2,232344649,35065535851]),
(2,[2,2,3,3,75683,11961132647281]),
(21,[2,2,2,3,5,4273,9603119,15711923]),
(3,[2,3,61,912253487,959792363]),
(2,[2,3,3,5,1265200439,16885865063]),
(11,[2,11,7559,32027,361012194373])
]

def certs12 : List (Nat × List Nat) := [
(2,[2,5,199,1621,966997,616401859]),
(2,[2,2,3,3,5,10682001945301181329]),
(2,[2,43,164789,135674580767923]),
(6,[2,2,3,11,11,139,757,8389,8999,166703]),
(2,[2,2,3,3,37,1443513776392051531]),
(5,[2,1447,664395421615139129]),
(2,[2,3,31,61,9027877,18771403501]),
(2,[2,2,89,2617,1585603,1301598317]),
(7,[2,7,7,19620003573002169791]),
(2,[2,2,3,7,11,2080909469863866493]),
(3,[2,2,2,2,74761,1607422611851611]),
(2,[2,2,13,23,10993,146243896629431]),
(5,[2,7,11,61,113,839,2158908308317]),
(6,[2,2,3,3,3,11,1602761,1009810659997]),
(2,[2,2,73,593,4139,2682824023573]),
(2,[2,3,192583,101504616502501061]),
(2,[2,2,379,77367006173751300121]),
(3,[2,2,2,367,1534787,26028601215439]),
(3,[2,2,7,17,67,50971,94651,762298169]),
(5,[2,46965163537,1248674256899]),
(2,[2,2,5,31,61810033,3060584171573]),
(5,[2,3,3,13,173,26263,110318589037177]),
(5,[2,2,2,2,2,13,17,17,975582091424399213]),
(7,[2,7,455827,18379213003336631]),
(2,[2,5,23,73,10037,695985789798751]),
(2,[2,2,3,7,11,11,977,11811247572503569]),
(2,[2,139883981,419234498907373]),
(17,[2,2,2,2,2,3,5,19,2383,5396797369498079]),
(3,[2,2,2,2,179,130423331,313997862259]),
(2,[2,3,61,320460058359035439847])
]

def certs13 : List (Nat × List Nat) := [
(7,[2,2551,366169,2390431,26263751]),
(17,[2,2,2,2,3,5,109,76067701,58940927063]),
(3,[2,2,2,2,2,7,59,191,46464535039000391])
]

def certs : List (Nat × List Nat) := certs0 ++ (certs1 ++ (certs2 ++ (certs3 ++ (certs4 ++ (certs5 ++ (certs6 ++ (certs7 ++ (certs8 ++ (certs9 ++ (certs10 ++ (certs11 ++ (certs12 ++ (certs13)))))))))))))

def allP : List Nat := certs.map pOf

theorem chunk0 : ∀ e ∈ certs0, okEntry allP e = true := by decide +kernel
theorem chunk1 : ∀ e ∈ certs1, okEntry allP e = true := by decide +kernel
theorem chunk2 : ∀ e ∈ certs2, okEntry allP e = true := by decide +kernel
theorem chunk3 : ∀ e ∈ certs3, okEntry allP e = true := by decide +kernel
theorem chunk4 : ∀ e ∈ certs4, okEntry allP e = true := by decide +kernel
theorem chunk5 : ∀ e ∈ certs5, okEntry allP e = true := by decide +kernel
theorem chunk6 : ∀ e ∈ certs6, okEntry allP e = true := by decide +kernel
theorem chunk7 : ∀ e ∈ certs7, okEntry allP e = true := by decide +kernel
theorem chunk8 : ∀ e ∈ certs8, okEntry allP e = true := by decide +kernel
theorem chunk9 : ∀ e ∈ certs9, okEntry allP e = true := by decide +kernel
theorem chunk10 : ∀ e ∈ certs10, okEntry allP e = true := by decide +kernel
theorem chunk11 : ∀ e ∈ certs11, okEntry allP e = true := by decide +kernel
theorem chunk12 : ∀ e ∈ certs12, okEntry allP e = true := by decide +kernel
theorem chunk13 : ∀ e ∈ certs13, okEntry allP e = true := by decide +kernel

def PP : List Nat := [1,2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130,7420738134810,304250263527210,13082761331670030,614889782588491410,32589158477190044730,1922760350154212639070,117288381359406970983270]

def PR : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def S0 : List Nat := [2,4,10,28,96,346,1428,6228,29872,160868,895679,5448206,34885542,228759798,1568298163,11417382971,87698582660,684947826799]

def OFF : List (List Nat) := [[0],[0,4],[0,6,10],[0,12,16,18],[0,22,28,30,36],[16,28,40,58,60,66],[18,40,42,58,70,72,78],[22,36,40,42,58,72,78,82],[36,46,52,66,78,100,108,130,192],[60,88,96,100,102,150,172,226,238,270],[0,66,82,88,108,112,130,150,156,228,256],[60,100,102,126,130,148,156,166,172,228,238,256],[70,106,150,190,210,222,268,270,432,442,448,522,562],[46,66,70,78,96,148,178,180,232,262,270,282,316,442],[106,108,180,240,316,346,366,408,418,430,442,460,486,490,520],[58,72,148,156,172,180,228,238,280,336,348,378,448,460,466,498],[60,88,100,150,172,198,222,256,372,382,448,462,466,598,616,726,862],[108,166,178,238,256,310,312,442,448,460,462,556,570,586,732,808,810,826]]

def rowOK (n Pn s0 : Nat) (offs : List Nat) : Bool :=
  decide (s0 * s0 ≤ 4 * Pn) && decide offs.Nodup &&
  offs.all (fun o => decide (o < s0 + 1) && allP.contains (Pn + 1 + o)) && (offs.length == n)

theorem tb_ok : ∀ m < 18, rowOK (m + 1) (PP.getD (m + 1) 0) (S0.getD m 0) (OFF.getD m []) = true := by
  decide +kernel

theorem pp_step : ∀ m < 18, PP.getD (m + 1) 0 = PP.getD m 0 * PR.getD m 0 := by decide +kernel

theorem prime_of_isPF (n : ℕ) (h : isPF 500 n = true) (hb : n < 1006009) : n.Prime := by
  obtain ⟨h2, hd⟩ := isPF_sound 500 n h (by omega)
  exact Nat.prime_def_lt'.mpr ⟨h2, hd⟩

theorem prime_dvd_prodL : ∀ (fs : List ℕ) (q : ℕ), q.Prime → q ∣ prodL fs →
    ∃ r ∈ fs, q ∣ r
  | [], q, hq, h => by
    have h1 : q ∣ 1 := h
    exact absurd (Nat.dvd_one.mp h1) hq.one_lt.ne'
  | r :: fs, q, hq, h => by
    have h' : q ∣ r * prodL fs := h
    rcases (Nat.Prime.dvd_mul hq).mp h' with h1 | h1
    · exact ⟨r, List.mem_cons.mpr (Or.inl rfl), h1⟩
    · obtain ⟨y, hy, hy'⟩ := prime_dvd_prodL fs q hq h1
      exact ⟨y, List.mem_cons.mpr (Or.inr hy), hy'⟩

theorem zpow_iff (p a k : ℕ) (hp1 : 1 < p) (hk : k < 2 ^ 256) :
    ((a : ZMod p) ^ k = 1) ↔ pmF p 256 a k = 1 := by
  rw [pmF_spec p 256 a k hk, ← Nat.cast_pow,
    ← (Nat.cast_one : ((1 : ℕ) : ZMod p) = 1), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hp1]

theorem lucas_nat (p a : ℕ) (fs : List ℕ) (hp1 : 1 < p) (hlt : p < 2 ^ 256)
    (hprod : prodL fs = p - 1) (hfs : ∀ r ∈ fs, r.Prime)
    (hfull : pmF p 256 a (p - 1) = 1)
    (htest : ∀ r ∈ fs, pmF p 256 a ((p - 1) / r) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · exact (zpow_iff p a (p - 1) hp1 (by omega)).mpr hfull
  · intro q hq hd hcontra
    obtain ⟨r, hr, hqr⟩ := prime_dvd_prodL fs q hq (by rw [hprod]; exact hd)
    have hrq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
    subst hrq
    exact htest q hr ((zpow_iff p a _ hp1
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).mp hcontra)

theorem all_sound (C : List (ℕ × List ℕ))
    (h : ∀ e ∈ C, okEntry (C.map pOf) e = true) : ∀ e ∈ C, (pOf e).Prime := by
  have key : ∀ n, ∀ e ∈ C, pOf e < n → (pOf e).Prime := by
    intro n
    induction n with
    | zero =>
      intro e _ hlt
      omega
    | succ n ih =>
      intro e he hlt
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := okEntry_facts _ e (h e he)
      apply lucas_nat (pOf e) e.1 e.2 h1 h2 h3
      · intro x hx
        obtain ⟨hxlt, hx'⟩ := h4 x hx
        rcases hx' with ⟨hb, ha⟩ | hm
        · exact prime_of_isPF x ha hb
        · obtain ⟨e', he', hpe⟩ := List.mem_map.mp hm
          rw [← hpe]
          exact ih e' he' (by omega)
      · exact h5
      · exact h6
  intro e he
  exact key (pOf e + 1) e he (by omega)

theorem forall_app {A B : List (ℕ × List ℕ)} {P : ℕ × List ℕ → Prop}
    (hA : ∀ e ∈ A, P e) (hB : ∀ e ∈ B, P e) : ∀ e ∈ A ++ B, P e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hA e h
  · exact hB e h

theorem certs_all : ∀ e ∈ certs, okEntry allP e = true := by
  unfold certs
  exact forall_app chunk0 (forall_app chunk1 (forall_app chunk2 (forall_app chunk3 (forall_app chunk4 (forall_app chunk5 (forall_app chunk6 (forall_app chunk7 (forall_app chunk8 (forall_app chunk9 (forall_app chunk10 (forall_app chunk11 (forall_app chunk12 (chunk13)))))))))))))

theorem mem_allP_prime (q : ℕ) (h : q ∈ allP) : q.Prime := by
  unfold allP at h
  obtain ⟨e, he, hee⟩ := List.mem_map.mp h
  rw [← hee]
  exact all_sound certs (fun e he => certs_all e he) e he

theorem nth_of (p i : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := hc ▸ Nat.nth_count hp

theorem nthp : ∀ i < 18, Nat.nth Nat.Prime i = PR.getD i 0 := by
  intro i hi
  interval_cases i <;> exact nth_of _ _ (by decide +kernel) (by decide +kernel)

theorem P_succ (n : ℕ) :
    OMA.S_oeis_a166678.P (n + 1) = OMA.S_oeis_a166678.P n * Nat.nth Nat.Prime n := by
  unfold OMA.S_oeis_a166678.P
  exact Finset.prod_range_succ _ _

theorem P_eq : ∀ n ≤ 18, OMA.S_oeis_a166678.P n = PP.getD n 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    unfold OMA.S_oeis_a166678.P
    rw [Finset.prod_range_zero]
    rfl
  | succ n ih =>
    intro h
    rw [P_succ, ih (by omega), nthp n (by omega)]
    exact (pp_step n (by omega)).symm

theorem window (Pn s0 : ℕ) (offs : List ℕ) (hs : s0 * s0 ≤ 4 * Pn) (hnd : offs.Nodup)
    (hlt : ∀ o ∈ offs, o < s0 + 1) (hp : ∀ o ∈ offs, (Pn + 1 + o).Prime) :
    offs.length ≤ Nat.primeCounting (Pn + 1 + Nat.sqrt (4 * Pn)) - Nat.primeCounting Pn := by
  have hsq : s0 ≤ Nat.sqrt (4 * Pn) := Nat.le_sqrt.mpr hs
  have hmono : Nat.primeCounting (Pn + 1 + s0) ≤ Nat.primeCounting (Pn + 1 + Nat.sqrt (4 * Pn)) :=
    Nat.monotone_primeCounting (by omega)
  have key : offs.length ≤ Nat.primeCounting (Pn + 1 + s0) - Nat.primeCounting Pn := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [show Pn + 1 + s0 + 1 = (Pn + 1) + (s0 + 1) by omega, Nat.count_add,
      Nat.add_sub_cancel_left, Nat.count_eq_card_filter_range,
      ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro o ho
    rw [List.mem_toFinset] at ho
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt o ho, hp o ho⟩
  omega

end R9A166678

theorem OMA.solution : OMA.R_oeis_a166678_R1.H1 := by
  intro n h1 h18
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrow := R9A166678.tb_ok m (by omega)
  unfold R9A166678.rowOK at hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hrow
  obtain ⟨⟨⟨hs, hnd⟩, hall⟩, hlen⟩ := hrow
  have hw := R9A166678.window _ _ _ hs hnd (fun o ho => (hall o ho).1)
    (fun o ho => R9A166678.mem_allP_prime _ (hall o ho).2)
  rw [hlen] at hw
  rw [R9A166678.P_eq (m + 1) h18]
  exact hw
