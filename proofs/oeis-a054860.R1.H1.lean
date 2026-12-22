import OMAReductions.R_oeis_a054860_R1
import Mathlib

-- Step oeis-a054860.R1.H1: Goldbach for even m ≤ 4096 and a(n) > 0 for 2n+1 ≤ 10^6.
-- Both are finite computations. Primality is decided by a trial-division function `trial`
-- (checked by the kernel, proved sound below). For odd N = 2n+1 we pick a prime r from a table
-- (indexed by N / 2000) with 4 ≤ N - r ≤ 4096, write N - r = p + q by the Goldbach part,
-- and sort p, q, r.

namespace OMA.Step_oeis_a054860_R1_H1

/-- Trial division: `trial n fuel d` checks that no `k` with `d ≤ k`, `k * k ≤ n` divides `n`. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else trial n fuel (d + 1)

def isPrimeB (n : ℕ) : Bool := 2 ≤ n && trial n 2000 2

lemma trial_sound (n : ℕ) (hn : 2 ≤ n) : ∀ fuel d, trial n fuel d = true → 2 ≤ d →
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) → n.Prime := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [trial] at h
  | succ fuel ih =>
    intro d h hd hk
    simp only [trial] at h
    split_ifs at h with h1 h2
    · by_contra hp
      have hsq := Nat.minFac_sq_le_self (by omega) hp
      have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hlt : n.minFac < d := by
        by_contra hge
        push Not at hge
        have : d * d ≤ n.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hge hge
        omega
      exact hk _ hm2 hlt (Nat.minFac_dvd n)
    · exact ih (d + 1) h (by omega) (fun k hk1 hk2 hkd => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with h3 | h3
        · exact hk k hk1 h3 hkd
        · subst h3; exact h2 (Nat.eq_zero_of_dvd_of_lt (by omega) (by omega) |> fun _ => Nat.mod_eq_zero_of_dvd hkd))

lemma isPrimeB_sound (n : ℕ) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact trial_sound n h.1 2000 2 h.2 le_rfl (fun k hk1 hk2 => by omega)

def gbOK : Bool :=
  (List.range' 2 2047).all (fun j => (List.range (2 * j + 1)).any
    (fun p => isPrimeB p && isPrimeB (2 * j - p)))

lemma gbOK_true : gbOK = true := by decide +kernel

lemma goldbach (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) (h5 : m ≤ 4096) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  have h := gbOK_true
  simp only [gbOK, List.all_eq_true, List.mem_range', List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at h
  obtain ⟨j, rfl⟩ := hm
  obtain ⟨p, hp, h1, h2⟩ := h j ⟨j - 2, by omega, by omega⟩
  exact ⟨p, 2 * j - p, isPrimeB_sound _ h1, isPrimeB_sound _ h2, by omega⟩

def P : List ℕ := [3, 3, 3989, 5987, 7993, 9973, 11987, 13967, 15991, 17989, 19993, 21991, 23993, 25981, 27983, 29989, 31991, 33967, 35993, 37993, 39989, 41983, 43991, 45989, 47981, 49993, 51991, 53993, 55987, 57991, 59981, 61991, 63977, 65993, 67993, 69991, 71993, 73973, 75991, 77983, 79987, 81973, 83987, 85991, 87991, 89989, 91969, 93983, 95989, 97987, 99991, 101987, 103993, 105983, 107981, 109987, 111977, 113989, 115987, 117991, 119993, 121993, 123989, 125963, 127979, 129971, 131969, 133993, 135979, 137993, 139991, 141991, 143981, 145991, 147977, 149993, 151969, 153991, 155921, 157991, 159979, 161983, 163993, 165983, 167987, 169991, 171947, 173993, 175993, 177979, 179989, 181981, 183979, 185993, 187987, 189989, 191977, 193993, 195991, 197971, 199967, 201979, 203989, 205993, 207973, 209987, 211979, 213989, 215983, 217981, 219983, 221989, 223969, 225989, 227993, 229981, 231967, 233993, 235979, 237977, 239977, 241993, 243989, 245989, 247993, 249989, 251983, 253993, 255989, 257993, 259993, 261983, 263983, 265987, 267961, 269987, 271981, 273979, 275987, 277993, 279991, 281993, 283979, 285983, 287977, 289987, 291983, 293989, 295993, 297991, 299993, 301993, 303983, 305971, 307969, 309989, 311981, 313993, 315977, 317987, 319993, 321991, 323987, 325993, 327983, 329993, 331973, 333989, 335957, 337973, 339991, 341993, 343963, 345979, 347993, 349981, 351991, 353963, 355969, 357989, 359987, 361993, 363989, 365983, 367957, 369991, 371981, 373987, 375983, 377981, 379993, 381991, 383987, 385991, 387977, 389989, 391987, 393989, 395971, 397981, 399989, 401993, 403993, 405991, 407993, 409993, 411991, 413981, 415993, 417983, 419959, 421987, 423991, 425989, 427993, 429991, 431993, 433981, 435983, 437977, 439991, 441971, 443987, 445969, 447991, 449989, 451987, 453991, 455993, 457987, 459961, 461983, 463993, 465989, 467977, 469993, 471959, 473987, 475991, 477991, 479971, 481963, 483991, 485993, 487979, 489989, 491983, 493993, 495983, 497993, 499979, 501971, 503989, 505979, 507979, 509989, 511991, 513991, 515993, 517991, 519989, 521993, 523987, 525983, 527993, 529987, 531989, 533993, 535991, 537991, 539993, 541993, 543971, 545959, 547957, 549979, 551981, 553991, 555967, 557987, 559991, 561983, 563987, 565979, 567991, 569983, 571973, 573977, 575987, 577981, 579983, 581983, 583991, 585989, 587989, 589993, 591973, 593993, 595981, 597967, 599993, 601981, 603989, 605993, 607993, 609991, 611993, 613993, 615971, 617983, 619987, 621983, 623989, 625979, 627973, 629989, 631993, 633991, 635989, 637939, 639983, 641981, 643991, 645979, 647987, 649991, 651971, 653993, 655987, 657983, 659983, 661993, 663991, 665993, 667991, 669989, 671981, 673991, 675979, 677983, 679993, 681983, 683983, 685991, 687977, 689987, 691991, 693989, 695939, 697993, 699967, 701969, 703991, 705989, 707983, 709991, 711983, 713987, 715991, 717989, 719989, 721991, 723977, 725993, 727981, 729991, 731981, 733991, 735983, 737981, 739969, 741991, 743989, 745993, 747991, 749993, 751987, 753983, 755977, 757993, 759973, 761993, 763967, 765991, 767957, 769987, 771973, 773989, 775987, 777989, 779993, 781987, 783953, 785963, 787993, 789979, 791993, 793981, 795983, 797987, 799993, 801989, 803989, 805991, 807973, 809993, 811991, 813991, 815989, 817987, 819991, 821993, 823993, 825991, 827989, 829993, 831983, 833977, 835993, 837979, 839981, 841987, 843911, 845989, 847993, 849991, 851971, 853981, 855989, 857981, 859987, 861979, 863983, 865993, 867991, 869989, 871993, 873991, 875983, 877949, 879979, 881987, 883991, 885991, 887989, 889963, 891991, 893989, 895987, 897983, 899981, 901993, 903979, 905963, 907969, 909977, 911969, 913981, 915991, 917993, 919979, 921989, 923987, 925987, 927973, 929983, 931981, 933979, 935971, 937991, 939989, 941989, 943967, 945983, 947987, 949987, 951967, 953987, 955993, 957991, 959969, 961993, 963979, 965989, 967979, 969989, 971989, 973957, 975991, 977971, 979987, 981983, 983993, 985993, 987991, 989981, 991987, 993983, 995989, 997991, 999983]

def tabOK : Bool :=
  (List.range 501).all (fun k => isPrimeB (P.getD k 3) && P.getD k 3 % 2 == 1 &&
    decide (P.getD k 3 + 4 ≤ max (2000 * k) 7) && decide (2000 * k + 1999 ≤ P.getD k 3 + 4096))

lemma tabOK_true : tabOK = true := by decide +kernel

lemma sorted (n x y z : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hs : x + y + z = 2 * n + 1) : 0 < OMA.S_oeis_a054860.a n := by
  unfold OMA.S_oeis_a054860.a
  rw [Finset.card_pos]
  have mk : ∀ u v w : ℕ, u.Prime → v.Prime → w.Prime → u ≤ v → v ≤ w → u + v + w = 2 * n + 1 →
      (Finset.filter (fun t : ℕ × ℕ × ℕ =>
        t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
          t.1 + t.2.1 + t.2.2 = 2 * n + 1)
        (Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2))).Nonempty := by
    intro u v w hu hv hw h1 h2 h3
    refine ⟨(u, v, w), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hu, hv, hw, h1, h2, h3⟩
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact mk x y z hx hy hz (by omega) (by omega) (by omega)
    | exact mk x z y hx hz hy (by omega) (by omega) (by omega)
    | exact mk y x z hy hx hz (by omega) (by omega) (by omega)
    | exact mk y z x hy hz hx (by omega) (by omega) (by omega)
    | exact mk z x y hz hx hy (by omega) (by omega) (by omega)
    | exact mk z y x hz hy hx (by omega) (by omega) (by omega)

end OMA.Step_oeis_a054860_R1_H1

open OMA.Step_oeis_a054860_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a054860_R1.H1 := by
  refine ⟨fun m hm h4 h5 => goldbach m hm h4 h5, ?_⟩
  intro n hn hN
  have h := tabOK_true
  simp only [tabOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  set k := (2 * n + 1) / 2000 with hk
  obtain ⟨⟨⟨hpr, hodd⟩, hlo⟩, hhi⟩ := h k (by omega)
  set r := P.getD k 3 with hr
  have hk1 : 2000 * k ≤ 2 * n + 1 := by omega
  have hk2 : 2 * n + 1 < 2000 * k + 2000 := by omega
  have hmax : max (2000 * k) 7 ≤ 2 * n + 1 := max_le hk1 (by omega)
  obtain ⟨p, q, hp, hq, hpq⟩ := goldbach (2 * n + 1 - r) ⟨(2 * n + 1 - r) / 2, by omega⟩
    (by omega) (by omega)
  exact sorted n p q r hp hq (isPrimeB_sound _ hpr) (by omega)
