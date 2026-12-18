import OMAReductions.R_mo_437727_R1

-- Credit: @sudaaa1
/-! Home-prime iteration for the 47 initial values from 2 through 48.
The lists below are certificates, not assumptions. The kernel checks every
factorization, each decimal concatenation and the primality of every endpoint. -/

namespace HomePrime48

open OMA.S_mo_437727

private abbrev CertifiedPrime := {p : ℕ // p.Prime}

private def values (ps : List CertifiedPrime) : List ℕ :=
  ps.map Subtype.val

private theorem factors_are_prime (ps : List CertifiedPrime) {q : ℕ}
    (hq : q ∈ values ps) : q.Prime := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact p.property

-- Digits are least-significant first. Squaring in ZMod keeps residues small.
private def powDigits {M : Type} [Monoid M] (a : M) : List ℕ → M
  | [] => 1
  | d :: ds => a ^ d * powDigits (a ^ 2) ds

private theorem powDigits_spec {M : Type} [Monoid M] (a : M) (ds : List ℕ) :
    powDigits a ds = a ^ Nat.ofDigits 2 ds := by
  induction ds generalizing a with
  | nil => simp [powDigits, Nat.ofDigits]
  | cons d ds ih =>
    rw [powDigits, ih, ← pow_mul, ← pow_add, Nat.ofDigits_cons]

private def residue (p w e : ℕ) : ZMod p :=
  powDigits (w : ZMod p) (Nat.digits 2 e)

private theorem residue_spec (p w e : ℕ) : residue p w e = (w : ZMod p) ^ e := by
  rw [residue, powDigits_spec, Nat.ofDigits_digits]

-- Lucas's criterion: w has order p - 1. Its proper-divisor tests only
-- need the distinct prime divisors of p - 1; repeated factors are harmless.
private def lucas (p w : ℕ) (fs : List CertifiedPrime)
    (product : (values fs).prod = p - 1)
    (full : residue p w (p - 1) = 1)
    (tests : (values fs).all (fun q => decide (residue p w ((p - 1) / q) ≠ 1)) = true) :
    CertifiedPrime :=
  ⟨p, by
    apply lucas_primality p (w : ZMod p) ((residue_spec ..) ▸ full)
    intro q hq hdiv
    have hm : q ∈ values fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun v hv => Nat.prime_iff.mp (factors_are_prime fs hv)) (product.symm ▸ hdiv)
    have htest := of_decide_eq_true (List.all_eq_true.mp tests q hm)
    simpa only [residue_spec] using htest⟩

-- Prime leaves and their Lucas certificates, in dependency order.
private def p2 : CertifiedPrime := ⟨2, by norm_num⟩
private def p3 : CertifiedPrime := ⟨3, by norm_num⟩
private def p5 : CertifiedPrime := ⟨5, by norm_num⟩
private def p7 : CertifiedPrime := ⟨7, by norm_num⟩
private def p11 : CertifiedPrime := ⟨11, by norm_num⟩
private def p13 : CertifiedPrime := ⟨13, by norm_num⟩
private def p17 : CertifiedPrime := ⟨17, by norm_num⟩
private def p19 : CertifiedPrime := ⟨19, by norm_num⟩
private def p23 : CertifiedPrime := ⟨23, by norm_num⟩
private def p29 : CertifiedPrime := ⟨29, by norm_num⟩
private def p31 : CertifiedPrime := ⟨31, by norm_num⟩
private def p37 : CertifiedPrime := ⟨37, by norm_num⟩
private def p41 : CertifiedPrime := ⟨41, by norm_num⟩
private def p43 : CertifiedPrime := ⟨43, by norm_num⟩
private def p47 : CertifiedPrime := ⟨47, by norm_num⟩
private def p53 : CertifiedPrime := ⟨53, by norm_num⟩
private def p59 : CertifiedPrime := ⟨59, by norm_num⟩
private def p61 : CertifiedPrime := ⟨61, by norm_num⟩
private def p67 : CertifiedPrime := ⟨67, by norm_num⟩
private def p71 : CertifiedPrime := ⟨71, by norm_num⟩
private def p73 : CertifiedPrime := ⟨73, by norm_num⟩
private def p79 : CertifiedPrime := ⟨79, by norm_num⟩
private def p83 : CertifiedPrime := ⟨83, by norm_num⟩
private def p89 : CertifiedPrime := ⟨89, by norm_num⟩
private def p97 : CertifiedPrime := ⟨97, by norm_num⟩
private def p101 : CertifiedPrime := ⟨101, by norm_num⟩
private def p109 : CertifiedPrime := ⟨109, by norm_num⟩
private def p113 : CertifiedPrime := ⟨113, by norm_num⟩
private def p137 : CertifiedPrime := ⟨137, by norm_num⟩
private def p139 : CertifiedPrime := ⟨139, by norm_num⟩
private def p149 : CertifiedPrime := ⟨149, by norm_num⟩
private def p163 : CertifiedPrime := ⟨163, by norm_num⟩
private def p173 : CertifiedPrime := ⟨173, by norm_num⟩
private def p199 : CertifiedPrime := ⟨199, by norm_num⟩
private def p211 : CertifiedPrime := ⟨211, by norm_num⟩
private def p223 : CertifiedPrime := ⟨223, by norm_num⟩
private def p227 : CertifiedPrime := ⟨227, by norm_num⟩
private def p229 : CertifiedPrime := ⟨229, by norm_num⟩
private def p233 : CertifiedPrime := ⟨233, by norm_num⟩
private def p239 : CertifiedPrime := ⟨239, by norm_num⟩
private def p251 : CertifiedPrime := ⟨251, by norm_num⟩
private def p271 : CertifiedPrime := ⟨271, by norm_num⟩
private def p311 : CertifiedPrime := ⟨311, by norm_num⟩
private def p313 : CertifiedPrime := ⟨313, by norm_num⟩
private def p317 : CertifiedPrime := ⟨317, by norm_num⟩
private def p331 : CertifiedPrime := ⟨331, by norm_num⟩
private def p347 : CertifiedPrime := ⟨347, by norm_num⟩
private def p359 : CertifiedPrime := ⟨359, by norm_num⟩
private def p367 : CertifiedPrime := ⟨367, by norm_num⟩
private def p373 : CertifiedPrime := ⟨373, by norm_num⟩
private def p379 : CertifiedPrime := ⟨379, by norm_num⟩
private def p401 : CertifiedPrime := ⟨401, by norm_num⟩
private def p467 : CertifiedPrime := ⟨467, by norm_num⟩
private def p541 : CertifiedPrime :=
  lucas 541 2 [p2, p2, p3, p3, p3, p5] (by decide) (by decide) (by decide)
private def p547 : CertifiedPrime :=
  lucas 547 2 [p2, p3, p7, p13] (by decide) (by decide) (by decide)
private def p607 : CertifiedPrime :=
  lucas 607 3 [p2, p3, p101] (by decide) (by decide) (by decide)
private def p613 : CertifiedPrime :=
  lucas 613 2 [p2, p2, p3, p3, p17] (by decide) (by decide) (by decide)
private def p653 : CertifiedPrime :=
  lucas 653 2 [p2, p2, p163] (by decide) (by decide) (by decide)
private def p709 : CertifiedPrime :=
  lucas 709 2 [p2, p2, p3, p59] (by decide) (by decide) (by decide)
private def p727 : CertifiedPrime :=
  lucas 727 5 [p2, p3, p11, p11] (by decide) (by decide) (by decide)
private def p193 : CertifiedPrime := ⟨193, by norm_num⟩
private def p773 : CertifiedPrime :=
  lucas 773 2 [p2, p2, p193] (by decide) (by decide) (by decide)
private def p809 : CertifiedPrime :=
  lucas 809 3 [p2, p2, p2, p101] (by decide) (by decide) (by decide)
private def p877 : CertifiedPrime :=
  lucas 877 2 [p2, p2, p3, p73] (by decide) (by decide) (by decide)
private def p911 : CertifiedPrime :=
  lucas 911 17 [p2, p5, p7, p13] (by decide) (by decide) (by decide)
private def p941 : CertifiedPrime :=
  lucas 941 2 [p2, p2, p5, p47] (by decide) (by decide) (by decide)
private def p127 : CertifiedPrime := ⟨127, by norm_num⟩
private def p509 : CertifiedPrime :=
  lucas 509 2 [p2, p2, p127] (by decide) (by decide) (by decide)
private def p1019 : CertifiedPrime :=
  lucas 1019 2 [p2, p509] (by decide) (by decide) (by decide)
private def p181 : CertifiedPrime := ⟨181, by norm_num⟩
private def p1087 : CertifiedPrime :=
  lucas 1087 3 [p2, p3, p181] (by decide) (by decide) (by decide)
private def p1129 : CertifiedPrime :=
  lucas 1129 11 [p2, p2, p2, p3, p47] (by decide) (by decide) (by decide)
private def p1153 : CertifiedPrime :=
  lucas 1153 5 [p2, p2, p2, p2, p2, p2, p2, p3, p3] (by decide) (by decide) (by decide)
private def p1481 : CertifiedPrime :=
  lucas 1481 3 [p2, p2, p2, p5, p37] (by decide) (by decide) (by decide)
private def p487 : CertifiedPrime := ⟨487, by norm_num⟩
private def p1949 : CertifiedPrime :=
  lucas 1949 2 [p2, p2, p487] (by decide) (by decide) (by decide)
private def p2161 : CertifiedPrime :=
  lucas 2161 23 [p2, p2, p2, p2, p3, p3, p3, p5] (by decide) (by decide) (by decide)
private def p2281 : CertifiedPrime :=
  lucas 2281 7 [p2, p2, p2, p3, p5, p19] (by decide) (by decide) (by decide)
private def p3251 : CertifiedPrime :=
  lucas 3251 6 [p2, p5, p5, p5, p13] (by decide) (by decide) (by decide)
private def p3391 : CertifiedPrime :=
  lucas 3391 3 [p2, p3, p5, p113] (by decide) (by decide) (by decide)
private def p577 : CertifiedPrime :=
  lucas 577 5 [p2, p2, p2, p2, p2, p2, p3, p3] (by decide) (by decide) (by decide)
private def p3463 : CertifiedPrime :=
  lucas 3463 3 [p2, p3, p577] (by decide) (by decide) (by decide)
private def p293 : CertifiedPrime := ⟨293, by norm_num⟩
private def p3517 : CertifiedPrime :=
  lucas 3517 2 [p2, p2, p3, p293] (by decide) (by decide) (by decide)
private def p1931 : CertifiedPrime :=
  lucas 1931 2 [p2, p5, p193] (by decide) (by decide) (by decide)
private def p3863 : CertifiedPrime :=
  lucas 3863 5 [p2, p1931] (by decide) (by decide) (by decide)
private def p4019 : CertifiedPrime :=
  lucas 4019 2 [p2, p7, p7, p41] (by decide) (by decide) (by decide)
private def p4583 : CertifiedPrime :=
  lucas 4583 5 [p2, p29, p79] (by decide) (by decide) (by decide)
private def p4651 : CertifiedPrime :=
  lucas 4651 3 [p2, p3, p5, p5, p31] (by decide) (by decide) (by decide)
private def p5107 : CertifiedPrime :=
  lucas 5107 2 [p2, p3, p23, p37] (by decide) (by decide) (by decide)
private def p6373 : CertifiedPrime :=
  lucas 6373 2 [p2, p2, p3, p3, p3, p59] (by decide) (by decide) (by decide)
private def p6397 : CertifiedPrime :=
  lucas 6397 2 [p2, p2, p3, p13, p41] (by decide) (by decide) (by decide)
private def p7039 : CertifiedPrime :=
  lucas 7039 3 [p2, p3, p3, p17, p23] (by decide) (by decide) (by decide)
private def p12739 : CertifiedPrime :=
  lucas 12739 2 [p2, p3, p11, p193] (by decide) (by decide) (by decide)
private def p13367 : CertifiedPrime :=
  lucas 13367 5 [p2, p41, p163] (by decide) (by decide) (by decide)
private def p593 : CertifiedPrime :=
  lucas 593 3 [p2, p2, p2, p2, p37] (by decide) (by decide) (by decide)
private def p17791 : CertifiedPrime :=
  lucas 17791 3 [p2, p3, p5, p593] (by decide) (by decide) (by decide)
private def p22073 : CertifiedPrime :=
  lucas 22073 3 [p2, p2, p2, p31, p89] (by decide) (by decide) (by decide)
private def p167 : CertifiedPrime := ⟨167, by norm_num⟩
private def p31397 : CertifiedPrime :=
  lucas 31397 2 [p2, p2, p47, p167] (by decide) (by decide) (by decide)
private def p1553 : CertifiedPrime :=
  lucas 1553 3 [p2, p2, p2, p2, p97] (by decide) (by decide) (by decide)
private def p46591 : CertifiedPrime :=
  lucas 46591 6 [p2, p3, p5, p1553] (by decide) (by decide) (by decide)
private def p2729 : CertifiedPrime :=
  lucas 2729 3 [p2, p2, p2, p11, p31] (by decide) (by decide) (by decide)
private def p49123 : CertifiedPrime :=
  lucas 49123 2 [p2, p3, p3, p2729] (by decide) (by decide) (by decide)
private def p103 : CertifiedPrime := ⟨103, by norm_num⟩
private def p1031 : CertifiedPrime :=
  lucas 1031 14 [p2, p5, p103] (by decide) (by decide) (by decide)
private def p2063 : CertifiedPrime :=
  lucas 2063 5 [p2, p1031] (by decide) (by decide) (by decide)
private def p53639 : CertifiedPrime :=
  lucas 53639 11 [p2, p13, p2063] (by decide) (by decide) (by decide)
private def p523 : CertifiedPrime :=
  lucas 523 2 [p2, p3, p3, p29] (by decide) (by decide) (by decide)
private def p71129 : CertifiedPrime :=
  lucas 71129 3 [p2, p2, p2, p17, p523] (by decide) (by decide) (by decide)
private def p5669 : CertifiedPrime :=
  lucas 5669 3 [p2, p2, p13, p109] (by decide) (by decide) (by decide)
private def p79367 : CertifiedPrime :=
  lucas 79367 5 [p2, p7, p5669] (by decide) (by decide) (by decide)
private def p118189 : CertifiedPrime :=
  lucas 118189 13 [p2, p2, p3, p3, p7, p7, p67] (by decide) (by decide) (by decide)
private def p130517 : CertifiedPrime :=
  lucas 130517 2 [p2, p2, p67, p487] (by decide) (by decide) (by decide)
private def p449 : CertifiedPrime := ⟨449, by norm_num⟩
private def p194867 : CertifiedPrime :=
  lucas 194867 5 [p2, p7, p31, p449] (by decide) (by decide) (by decide)
private def p131 : CertifiedPrime := ⟨131, by norm_num⟩
private def p1049 : CertifiedPrime :=
  lucas 1049 3 [p2, p2, p2, p131] (by decide) (by decide) (by decide)
private def p241271 : CertifiedPrime :=
  lucas 241271 7 [p2, p5, p23, p1049] (by decide) (by decide) (by decide)
private def p68449 : CertifiedPrime :=
  lucas 68449 7 [p2, p2, p2, p2, p2, p3, p23, p31] (by decide) (by decide) (by decide)
private def p273797 : CertifiedPrime :=
  lucas 273797 2 [p2, p2, p68449] (by decide) (by decide) (by decide)
private def p277 : CertifiedPrime := ⟨277, by norm_num⟩
private def p12743 : CertifiedPrime :=
  lucas 12743 5 [p2, p23, p277] (by decide) (by decide) (by decide)
private def p331319 : CertifiedPrime :=
  lucas 331319 7 [p2, p13, p12743] (by decide) (by decide) (by decide)
private def p1783 : CertifiedPrime :=
  lucas 1783 10 [p2, p3, p3, p3, p3, p11] (by decide) (by decide) (by decide)
private def p502807 : CertifiedPrime :=
  lucas 502807 3 [p2, p3, p47, p1783] (by decide) (by decide) (by decide)
private def p8443 : CertifiedPrime :=
  lucas 8443 2 [p2, p3, p3, p7, p67] (by decide) (by decide) (by decide)
private def p33773 : CertifiedPrime :=
  lucas 33773 2 [p2, p2, p8443] (by decide) (by decide) (by decide)
private def p810553 : CertifiedPrime :=
  lucas 810553 10 [p2, p2, p2, p3, p33773] (by decide) (by decide) (by decide)
private def p4327 : CertifiedPrime :=
  lucas 4327 3 [p2, p3, p7, p103] (by decide) (by decide) (by decide)
private def p458663 : CertifiedPrime :=
  lucas 458663 5 [p2, p53, p4327] (by decide) (by decide) (by decide)
private def p917327 : CertifiedPrime :=
  lucas 917327 5 [p2, p458663] (by decide) (by decide) (by decide)
private def p302567 : CertifiedPrime :=
  lucas 302567 5 [p2, p11, p17, p809] (by decide) (by decide) (by decide)
private def p1815403 : CertifiedPrime :=
  lucas 1815403 5 [p2, p3, p302567] (by decide) (by decide) (by decide)
private def p929 : CertifiedPrime :=
  lucas 929 3 [p2, p2, p2, p2, p2, p29] (by decide) (by decide) (by decide)
private def p2062381 : CertifiedPrime :=
  lucas 2062381 2 [p2, p2, p3, p5, p37, p929] (by decide) (by decide) (by decide)
private def p1429 : CertifiedPrime :=
  lucas 1429 6 [p2, p2, p3, p7, p17] (by decide) (by decide) (by decide)
private def p5717 : CertifiedPrime :=
  lucas 5717 2 [p2, p2, p1429] (by decide) (by decide) (by decide)
private def p2675557 : CertifiedPrime :=
  lucas 2675557 2 [p2, p2, p3, p3, p13, p5717] (by decide) (by decide) (by decide)
private def p3147049 : CertifiedPrime :=
  lucas 3147049 19 [p2, p2, p2, p3, p3, p109, p401] (by decide) (by decide) (by decide)
private def p859 : CertifiedPrime :=
  lucas 859 2 [p2, p3, p11, p13] (by decide) (by decide) (by decide)
private def p3411949 : CertifiedPrime :=
  lucas 3411949 2 [p2, p2, p3, p331, p859] (by decide) (by decide) (by decide)
private def p5953 : CertifiedPrime :=
  lucas 5953 7 [p2, p2, p2, p2, p2, p2, p3, p31] (by decide) (by decide) (by decide)
private def p4786213 : CertifiedPrime :=
  lucas 4786213 2 [p2, p2, p3, p67, p5953] (by decide) (by decide) (by decide)
private def p106019 : CertifiedPrime :=
  lucas 106019 2 [p2, p11, p61, p79] (by decide) (by decide) (by decide)
private def p5088913 : CertifiedPrime :=
  lucas 5088913 13 [p2, p2, p2, p2, p3, p106019] (by decide) (by decide) (by decide)
private def p8761 : CertifiedPrime :=
  lucas 8761 23 [p2, p2, p2, p3, p5, p73] (by decide) (by decide) (by decide)
private def p192743 : CertifiedPrime :=
  lucas 192743 5 [p2, p11, p8761] (by decide) (by decide) (by decide)
private def p5782291 : CertifiedPrime :=
  lucas 5782291 2 [p2, p3, p5, p192743] (by decide) (by decide) (by decide)
private def p433 : CertifiedPrime := ⟨433, by norm_num⟩
private def p11123771 : CertifiedPrime :=
  lucas 11123771 2 [p2, p5, p7, p367, p433] (by decide) (by decide) (by decide)
private def p827 : CertifiedPrime :=
  lucas 827 2 [p2, p7, p59] (by decide) (by decide) (by decide)
private def p11579 : CertifiedPrime :=
  lucas 11579 2 [p2, p7, p827] (by decide) (by decide) (by decide)
private def p23159 : CertifiedPrime :=
  lucas 23159 11 [p2, p11579] (by decide) (by decide) (by decide)
private def p15748121 : CertifiedPrime :=
  lucas 15748121 3 [p2, p2, p2, p5, p17, p23159] (by decide) (by decide) (by decide)
private def p20981 : CertifiedPrime :=
  lucas 20981 2 [p2, p2, p5, p1049] (by decide) (by decide) (by decide)
private def p31219729 : CertifiedPrime :=
  lucas 31219729 11 [p2, p2, p2, p2, p3, p31, p20981] (by decide) (by decide) (by decide)
private def p967 : CertifiedPrime :=
  lucas 967 5 [p2, p3, p7, p23] (by decide) (by decide) (by decide)
private def p8179 : CertifiedPrime :=
  lucas 8179 2 [p2, p3, p29, p47] (by decide) (by decide) (by decide)
private def p31636373 : CertifiedPrime :=
  lucas 31636373 2 [p2, p2, p967, p8179] (by decide) (by decide) (by decide)
private def p2341 : CertifiedPrime :=
  lucas 2341 7 [p2, p2, p3, p3, p5, p13] (by decide) (by decide) (by decide)
private def p92745739 : CertifiedPrime :=
  lucas 92745739 2 [p2, p3, p3, p31, p71, p2341] (by decide) (by decide) (by decide)
private def p17659 : CertifiedPrime :=
  lucas 17659 3 [p2, p3, p3, p3, p3, p109] (by decide) (by decide) (by decide)
private def p388499 : CertifiedPrime :=
  lucas 388499 2 [p2, p11, p17659] (by decide) (by decide) (by decide)
private def p496501723 : CertifiedPrime :=
  lucas 496501723 2 [p2, p3, p3, p71, p388499] (by decide) (by decide) (by decide)
private def p307 : CertifiedPrime := ⟨307, by norm_num⟩
private def p38069 : CertifiedPrime :=
  lucas 38069 2 [p2, p2, p31, p307] (by decide) (by decide) (by decide)
private def p761381 : CertifiedPrime :=
  lucas 761381 2 [p2, p2, p5, p38069] (by decide) (by decide) (by decide)
private def p835996339 : CertifiedPrime :=
  lucas 835996339 3 [p2, p3, p3, p61, p761381] (by decide) (by decide) (by decide)
private def p938953 : CertifiedPrime :=
  lucas 938953 10 [p2, p2, p2, p3, p3, p3, p3, p3, p3, p7, p23] (by decide) (by decide) (by decide)
private def p1034726207 : CertifiedPrime :=
  lucas 1034726207 5 [p2, p19, p29, p938953] (by decide) (by decide) (by decide)
private def p1409 : CertifiedPrime :=
  lucas 1409 3 [p2, p2, p2, p2, p2, p2, p2, p11] (by decide) (by decide) (by decide)
private def p1130063089 : CertifiedPrime :=
  lucas 1130063089 17 [p2, p2, p2, p2, p3, p7, p7, p11, p31, p1409] (by decide) (by decide) (by decide)
private def p503 : CertifiedPrime :=
  lucas 503 5 [p2, p251] (by decide) (by decide) (by decide)
private def p1279 : CertifiedPrime :=
  lucas 1279 3 [p2, p3, p3, p71] (by decide) (by decide) (by decide)
private def p12791 : CertifiedPrime :=
  lucas 12791 7 [p2, p5, p1279] (by decide) (by decide) (by decide)
private def p25583 : CertifiedPrime :=
  lucas 25583 5 [p2, p12791] (by decide) (by decide) (by decide)
private def p2084656339 : CertifiedPrime :=
  lucas 2084656339 3 [p2, p3, p3, p3, p3, p503, p25583] (by decide) (by decide) (by decide)
private def p1039 : CertifiedPrime :=
  lucas 1039 3 [p2, p3, p173] (by decide) (by decide) (by decide)
private def p173741 : CertifiedPrime :=
  lucas 173741 3 [p2, p2, p5, p7, p17, p73] (by decide) (by decide) (by decide)
private def p3610337981 : CertifiedPrime :=
  lucas 3610337981 2 [p2, p2, p5, p1039, p173741] (by decide) (by decide) (by decide)
private def p93059 : CertifiedPrime :=
  lucas 93059 2 [p2, p7, p17, p17, p23] (by decide) (by decide) (by decide)
private def p22815088913 : CertifiedPrime :=
  lucas 22815088913 5 [p2, p2, p2, p2, p7, p11, p199, p93059] (by decide) (by decide) (by decide)
private def p719 : CertifiedPrime :=
  lucas 719 11 [p2, p359] (by decide) (by decide) (by decide)
private def p1439 : CertifiedPrime :=
  lucas 1439 7 [p2, p719] (by decide) (by decide) (by decide)
private def p25903 : CertifiedPrime :=
  lucas 25903 5 [p2, p3, p3, p1439] (by decide) (by decide) (by decide)
private def p6372139 : CertifiedPrime :=
  lucas 6372139 2 [p2, p3, p41, p25903] (by decide) (by decide) (by decide)
private def p43011938251 : CertifiedPrime :=
  lucas 43011938251 2 [p2, p3, p3, p3, p5, p5, p5, p6372139] (by decide) (by decide) (by decide)
private def p2399 : CertifiedPrime :=
  lucas 2399 11 [p2, p11, p109] (by decide) (by decide) (by decide)
private def p25889 : CertifiedPrime :=
  lucas 25889 3 [p2, p2, p2, p2, p2, p809] (by decide) (by decide) (by decide)
private def p745292533 : CertifiedPrime :=
  lucas 745292533 5 [p2, p2, p3, p2399, p25889] (by decide) (by decide) (by decide)
private def p655857429041 : CertifiedPrime :=
  lucas 655857429041 3 [p2, p2, p2, p2, p5, p11, p745292533] (by decide) (by decide) (by decide)
private def p991 : CertifiedPrime :=
  lucas 991 6 [p2, p3, p3, p5, p11] (by decide) (by decide) (by decide)
private def p28949093 : CertifiedPrime :=
  lucas 28949093 2 [p2, p2, p67, p109, p991] (by decide) (by decide) (by decide)
private def p1832651281459 : CertifiedPrime :=
  lucas 1832651281459 2 [p2, p3, p3, p3517, p28949093] (by decide) (by decide) (by decide)
private def p157 : CertifiedPrime := ⟨157, by norm_num⟩
private def p2339 : CertifiedPrime :=
  lucas 2339 2 [p2, p7, p167] (by decide) (by decide) (by decide)
private def p4679 : CertifiedPrime :=
  lucas 4679 11 [p2, p2339] (by decide) (by decide) (by decide)
private def p2952795526741 : CertifiedPrime :=
  lucas 2952795526741 2 [p2, p2, p3, p3, p5, p137, p157, p163, p4679] (by decide) (by decide) (by decide)
private def p1709 : CertifiedPrime :=
  lucas 1709 3 [p2, p2, p7, p61] (by decide) (by decide) (by decide)
private def p647 : CertifiedPrime :=
  lucas 647 5 [p2, p17, p19] (by decide) (by decide) (by decide)
private def p147517 : CertifiedPrime :=
  lucas 147517 2 [p2, p2, p3, p19, p647] (by decide) (by decide) (by decide)
private def p3314192745739 : CertifiedPrime :=
  lucas 3314192745739 3 [p2, p3, p7, p313, p1709, p147517] (by decide) (by decide) (by decide)
private def p2081 : CertifiedPrime :=
  lucas 2081 3 [p2, p2, p2, p2, p2, p5, p13] (by decide) (by decide) (by decide)
private def p4226527 : CertifiedPrime :=
  lucas 4226527 5 [p2, p3, p3, p3, p23, p41, p83] (by decide) (by decide) (by decide)
private def p8496358995643 : CertifiedPrime :=
  lucas 8496358995643 2 [p2, p3, p7, p23, p2081, p4226527] (by decide) (by decide) (by decide)
private def p419 : CertifiedPrime := ⟨419, by norm_num⟩
private def p1061 : CertifiedPrime :=
  lucas 1061 2 [p2, p2, p5, p53] (by decide) (by decide) (by decide)
private def p1171 : CertifiedPrime :=
  lucas 1171 2 [p2, p3, p3, p5, p13] (by decide) (by decide) (by decide)
private def p2484863 : CertifiedPrime :=
  lucas 2484863 5 [p2, p1061, p1171] (by decide) (by decide) (by decide)
private def p14909179 : CertifiedPrime :=
  lucas 14909179 2 [p2, p3, p2484863] (by decide) (by decide) (by decide)
private def p162420596027 : CertifiedPrime :=
  lucas 162420596027 2 [p2, p13, p419, p14909179] (by decide) (by decide) (by decide)
private def p54898161457127 : CertifiedPrime :=
  lucas 54898161457127 5 [p2, p13, p13, p162420596027] (by decide) (by decide) (by decide)
private def p449699 : CertifiedPrime :=
  lucas 449699 2 [p2, p37, p59, p103] (by decide) (by decide) (by decide)
private def p8000145211 : CertifiedPrime :=
  lucas 8000145211 7 [p2, p3, p5, p593, p449699] (by decide) (by decide) (by decide)
private def p1591356884791277 : CertifiedPrime :=
  lucas 1591356884791277 2 [p2, p2, p223, p223, p8000145211] (by decide) (by decide) (by decide)
private def p491 : CertifiedPrime := ⟨491, by norm_num⟩
private def p983 : CertifiedPrime :=
  lucas 983 5 [p2, p491] (by decide) (by decide) (by decide)
private def p3019 : CertifiedPrime :=
  lucas 3019 2 [p2, p3, p503] (by decide) (by decide) (by decide)
private def p5839 : CertifiedPrime :=
  lucas 5839 6 [p2, p3, p7, p139] (by decide) (by decide) (by decide)
private def p2688237874641409 : CertifiedPrime :=
  lucas 2688237874641409 7 [p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p101, p983, p3019, p5839] (by decide) (by decide) (by decide)
private def p443 : CertifiedPrime := ⟨443, by norm_num⟩
private def p3539 : CertifiedPrime :=
  lucas 3539 2 [p2, p29, p61] (by decide) (by decide) (by decide)
private def p1009 : CertifiedPrime :=
  lucas 1009 11 [p2, p2, p2, p2, p3, p3, p7] (by decide) (by decide) (by decide)
private def p1013 : CertifiedPrime :=
  lucas 1013 3 [p2, p2, p11, p23] (by decide) (by decide) (by decide)
private def p6079 : CertifiedPrime :=
  lucas 6079 17 [p2, p3, p1013] (by decide) (by decide) (by decide)
private def p36802267 : CertifiedPrime :=
  lucas 36802267 5 [p2, p3, p1009, p6079] (by decide) (by decide) (by decide)
private def p1562918674957 : CertifiedPrime :=
  lucas 1562918674957 2 [p2, p2, p3, p3539, p36802267] (by decide) (by decide) (by decide)
private def p8308475676071413 : CertifiedPrime :=
  lucas 8308475676071413 5 [p2, p2, p3, p443, p1562918674957] (by decide) (by decide) (by decide)
private def p3709 : CertifiedPrime :=
  lucas 3709 2 [p2, p2, p3, p3, p103] (by decide) (by decide) (by decide)
private def p33073 : CertifiedPrime :=
  lucas 33073 5 [p2, p2, p2, p2, p3, p13, p53] (by decide) (by decide) (by decide)
private def p3175009 : CertifiedPrime :=
  lucas 3175009 7 [p2, p2, p2, p2, p2, p3, p33073] (by decide) (by decide) (by decide)
private def p11251223678242069 : CertifiedPrime :=
  lucas 11251223678242069 2 [p2, p2, p3, p103, p773, p3709, p3175009] (by decide) (by decide) (by decide)
private def p151 : CertifiedPrime := ⟨151, by norm_num⟩
private def p1453 : CertifiedPrime :=
  lucas 1453 2 [p2, p2, p3, p11, p11] (by decide) (by decide) (by decide)
private def p5813 : CertifiedPrime :=
  lucas 5813 2 [p2, p2, p1453] (by decide) (by decide) (by decide)
private def p1755527 : CertifiedPrime :=
  lucas 1755527 5 [p2, p151, p5813] (by decide) (by decide) (by decide)
private def p1621 : CertifiedPrime :=
  lucas 1621 2 [p2, p2, p3, p3, p3, p3, p5] (by decide) (by decide) (by decide)
private def p10781 : CertifiedPrime :=
  lucas 10781 10 [p2, p2, p5, p7, p7, p11] (by decide) (by decide) (by decide)
private def p862481 : CertifiedPrime :=
  lucas 862481 3 [p2, p2, p2, p2, p5, p10781] (by decide) (by decide) (by decide)
private def p472551614939 : CertifiedPrime :=
  lucas 472551614939 2 [p2, p13, p13, p1621, p862481] (by decide) (by decide) (by decide)
set_option maxRecDepth 4096 in
private def p3318308475676071413 : CertifiedPrime :=
  lucas 3318308475676071413 2 [p2, p2, p1755527, p472551614939] (by decide) (by decide) (by decide)
private def p16649 : CertifiedPrime :=
  lucas 16649 3 [p2, p2, p2, p2081] (by decide) (by decide) (by decide)
private def p1331921 : CertifiedPrime :=
  lucas 1331921 3 [p2, p2, p2, p2, p5, p16649] (by decide) (by decide) (by decide)
private def p14251 : CertifiedPrime :=
  lucas 14251 3 [p2, p3, p5, p5, p5, p19] (by decide) (by decide) (by decide)
private def p2992711 : CertifiedPrime :=
  lucas 2992711 3 [p2, p3, p5, p7, p14251] (by decide) (by decide) (by decide)
private def p2567746039 : CertifiedPrime :=
  lucas 2567746039 12 [p2, p3, p11, p13, p2992711] (by decide) (by decide) (by decide)
private def p3331113965338635107 : CertifiedPrime :=
  lucas 3331113965338635107 2 [p2, p487, p1331921, p2567746039] (by decide) (by decide) (by decide)
private def p107 : CertifiedPrime := ⟨107, by norm_num⟩
private def p2141 : CertifiedPrime :=
  lucas 2141 2 [p2, p2, p5, p107] (by decide) (by decide) (by decide)
private def p4283 : CertifiedPrime :=
  lucas 4283 2 [p2, p2141] (by decide) (by decide) (by decide)
private def p9421 : CertifiedPrime :=
  lucas 9421 2 [p2, p2, p3, p5, p157] (by decide) (by decide) (by decide)
private def p17497 : CertifiedPrime :=
  lucas 17497 5 [p2, p2, p2, p3, p3, p3, p3, p3, p3, p3] (by decide) (by decide) (by decide)
private def p17921 : CertifiedPrime :=
  lucas 17921 3 [p2, p2, p2, p2, p2, p2, p2, p2, p2, p5, p7] (by decide) (by decide) (by decide)
private def p1051653891994613 : CertifiedPrime :=
  lucas 1051653891994613 2 [p2, p2, p89, p9421, p17497, p17921] (by decide) (by decide) (by decide)
set_option maxRecDepth 4096 in
private def p1540447897839221197819 : CertifiedPrime :=
  lucas 1540447897839221197819 2 [p2, p3, p3, p19, p4283, p1051653891994613] (by decide) (by decide) (by decide)
set_option maxRecDepth 4096 in
private def p6161791591356884791277 : CertifiedPrime :=
  lucas 6161791591356884791277 2 [p2, p2, p1540447897839221197819] (by decide) (by decide) (by decide)

private abbrev ReachesPrime (x : ℕ) := ∃ k : ℕ, (step^[k] x).Prime

private theorem finish (p : CertifiedPrime) : ReachesPrime p.val :=
  ⟨0, p.property⟩

-- One certified row of a chain. Uniqueness of the sorted prime
-- factorization identifies the list used by the original definition of step.
private theorem link {x y : ℕ} (ps : List CertifiedPrime)
    (product : (values ps).prod = x)
    (ordered : (values ps).Pairwise (· ≤ ·))
    (digits : (values ps).foldl
      (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0 = y)
    (tail : ReachesPrime y) : ReachesPrime x := by
  have perm := Nat.primeFactorsList_unique product (fun _ h => factors_are_prime ps h)
  have eqf : values ps = x.primeFactorsList :=
    perm.eq_of_sortedLE ordered.sortedLE (Nat.primeFactorsList_sorted x)
  have hstep : step x = y := by simpa only [step, ← eqf] using digits
  obtain ⟨n, hn⟩ := tail
  exact ⟨n + 1, by rwa [Function.iterate_succ_apply, hstep]⟩

-- Each row gives the ascending factors and a previously certified tail.
private theorem hit22 : ReachesPrime 22 :=
  link [p2, p11] (by decide) (by decide) (by decide) (finish p211)
private theorem hit4 : ReachesPrime 4 :=
  link [p2, p2] (by decide) (by decide) (by decide) hit22
private theorem hit6 : ReachesPrime 6 :=
  link [p2, p3] (by decide) (by decide) (by decide) (finish p23)
private theorem hit531832651281459 : ReachesPrime 531832651281459 :=
  link [p3, p3, p3, p11, p139, p653, p3863, p5107] (by decide) (by decide) (by decide) (finish p3331113965338635107)
private theorem hit97130517917327 : ReachesPrime 97130517917327 :=
  link [p53, p1832651281459] (by decide) (by decide) (by decide) hit531832651281459
private theorem hit11613496501723 : ReachesPrime 11613496501723 :=
  link [p97, p130517, p917327] (by decide) (by decide) (by decide) hit97130517917327
private theorem hit3347911118189 : ReachesPrime 3347911118189 :=
  link [p11, p613, p496501723] (by decide) (by decide) (by decide) hit11613496501723
private theorem hit112084656339 : ReachesPrime 112084656339 :=
  link [p3, p347, p911, p118189] (by decide) (by decide) (by decide) hit3347911118189
private theorem hit22931219729 : ReachesPrime 22931219729 :=
  link [p11, p2084656339] (by decide) (by decide) (by decide) hit112084656339
private theorem hit7149317941 : ReachesPrime 7149317941 :=
  link [p229, p31219729] (by decide) (by decide) (by decide) hit22931219729
private theorem hit311123771 : ReachesPrime 311123771 :=
  link [p7, p149, p317, p941] (by decide) (by decide) (by decide) hit7149317941
private theorem hit33371313 : ReachesPrime 33371313 :=
  link [p3, p11123771] (by decide) (by decide) (by decide) hit311123771
private theorem hit31941 : ReachesPrime 31941 :=
  link [p3, p3, p3, p7, p13, p13] (by decide) (by decide) (by decide) hit33371313
private theorem hit2337 : ReachesPrime 2337 :=
  link [p3, p19, p41] (by decide) (by decide) (by decide) hit31941
private theorem hit222 : ReachesPrime 222 :=
  link [p2, p3, p37] (by decide) (by decide) (by decide) hit2337
private theorem hit8 : ReachesPrime 8 :=
  link [p2, p2, p2] (by decide) (by decide) (by decide) hit222
private theorem hit33 : ReachesPrime 33 :=
  link [p3, p11] (by decide) (by decide) (by decide) (finish p311)
private theorem hit9 : ReachesPrime 9 :=
  link [p3, p3] (by decide) (by decide) (by decide) hit33
private theorem hit511 : ReachesPrime 511 :=
  link [p7, p73] (by decide) (by decide) (by decide) (finish p773)
private theorem hit55 : ReachesPrime 55 :=
  link [p5, p11] (by decide) (by decide) (by decide) hit511
private theorem hit25 : ReachesPrime 25 :=
  link [p5, p5] (by decide) (by decide) (by decide) hit55
private theorem hit10 : ReachesPrime 10 :=
  link [p2, p5] (by decide) (by decide) (by decide) hit25
private theorem hit12 : ReachesPrime 12 :=
  link [p2, p2, p3] (by decide) (by decide) (by decide) (finish p223)
private theorem hit4771 : ReachesPrime 4771 :=
  link [p13, p367] (by decide) (by decide) (by decide) (finish p13367)
private theorem hit3337 : ReachesPrime 3337 :=
  link [p47, p71] (by decide) (by decide) (by decide) hit4771
private theorem hit333 : ReachesPrime 333 :=
  link [p3, p3, p37] (by decide) (by decide) (by decide) hit3337
private theorem hit27 : ReachesPrime 27 :=
  link [p3, p3, p3] (by decide) (by decide) (by decide) hit333
private theorem hit14 : ReachesPrime 14 :=
  link [p2, p7] (by decide) (by decide) (by decide) hit27
private theorem hit319 : ReachesPrime 319 :=
  link [p11, p29] (by decide) (by decide) (by decide) (finish p1129)
private theorem hit57 : ReachesPrime 57 :=
  link [p3, p19] (by decide) (by decide) (by decide) hit319
private theorem hit35 : ReachesPrime 35 :=
  link [p5, p7] (by decide) (by decide) (by decide) hit57
private theorem hit15 : ReachesPrime 15 :=
  link [p3, p5] (by decide) (by decide) (by decide) hit35
private theorem hit3116397 : ReachesPrime 3116397 :=
  link [p3, p163, p6373] (by decide) (by decide) (by decide) (finish p31636373)
private theorem hit211101 : ReachesPrime 211101 :=
  link [p3, p11, p6397] (by decide) (by decide) (by decide) hit3116397
private theorem hit2222 : ReachesPrime 2222 :=
  link [p2, p11, p101] (by decide) (by decide) (by decide) hit211101
private theorem hit16 : ReachesPrime 16 :=
  link [p2, p2, p2, p2] (by decide) (by decide) (by decide) hit2222
private theorem hit18 : ReachesPrime 18 :=
  link [p2, p3, p3] (by decide) (by decide) (by decide) (finish p233)
private theorem hit772688237874641409 : ReachesPrime 772688237874641409 :=
  link [p3, p31, p8308475676071413] (by decide) (by decide) (by decide) (finish p3318308475676071413)
private theorem hit131723655857429041 : ReachesPrime 131723655857429041 :=
  link [p7, p7, p2688237874641409] (by decide) (by decide) (by decide) hit772688237874641409
private theorem hit3333723311815403 : ReachesPrime 3333723311815403 :=
  link [p13, p17, p23, p655857429041] (by decide) (by decide) (by decide) hit131723655857429041
private theorem hit733914786213 : ReachesPrime 733914786213 :=
  link [p3, p3, p3, p3, p7, p23, p31, p1815403] (by decide) (by decide) (by decide) hit3333723311815403
private theorem hit113610337981 : ReachesPrime 113610337981 :=
  link [p7, p3391, p4786213] (by decide) (by decide) (by decide) hit733914786213
private theorem hit39713717791 : ReachesPrime 39713717791 :=
  link [p11, p3610337981] (by decide) (by decide) (by decide) hit113610337981
private theorem hit709273797 : ReachesPrime 709273797 :=
  link [p3, p97, p137, p17791] (by decide) (by decide) (by decide) hit39713717791
private theorem hit194122073 : ReachesPrime 194122073 :=
  link [p709, p273797] (by decide) (by decide) (by decide) hit709273797
private theorem hit17194867 : ReachesPrime 17194867 :=
  link [p19, p41, p22073] (by decide) (by decide) (by decide) hit194122073
private theorem hit3312739 : ReachesPrime 3312739 :=
  link [p17, p194867] (by decide) (by decide) (by decide) hit17194867
private theorem hit114651 : ReachesPrime 114651 :=
  link [p3, p3, p12739] (by decide) (by decide) (by decide) hit3312739
private theorem hit51161 : ReachesPrime 51161 :=
  link [p11, p4651] (by decide) (by decide) (by decide) hit114651
private theorem hit3355 : ReachesPrime 3355 :=
  link [p5, p11, p61] (by decide) (by decide) (by decide) hit51161
private theorem hit225 : ReachesPrime 225 :=
  link [p3, p3, p5, p5] (by decide) (by decide) (by decide) hit3355
private theorem hit20 : ReachesPrime 20 :=
  link [p2, p2, p5] (by decide) (by decide) (by decide) hit225
private theorem hit21 : ReachesPrime 21 :=
  link [p3, p7] (by decide) (by decide) (by decide) (finish p37)
private theorem hit2223 : ReachesPrime 2223 :=
  link [p3, p3, p13, p19] (by decide) (by decide) (by decide) (finish p331319)
private theorem hit24 : ReachesPrime 24 :=
  link [p2, p2, p2, p3] (by decide) (by decide) (by decide) hit2223
private theorem hit753 : ReachesPrime 753 :=
  link [p3, p251] (by decide) (by decide) (by decide) (finish p3251)
private theorem hit371 : ReachesPrime 371 :=
  link [p7, p53] (by decide) (by decide) (by decide) hit753
private theorem hit213 : ReachesPrime 213 :=
  link [p3, p71] (by decide) (by decide) (by decide) hit371
private theorem hit26 : ReachesPrime 26 :=
  link [p2, p13] (by decide) (by decide) (by decide) hit213
private theorem hit28 : ReachesPrime 28 :=
  link [p2, p2, p7] (by decide) (by decide) (by decide) (finish p227)
private theorem hit235 : ReachesPrime 235 :=
  link [p5, p47] (by decide) (by decide) (by decide) (finish p547)
private theorem hit30 : ReachesPrime 30 :=
  link [p2, p3, p5] (by decide) (by decide) (by decide) hit235
private theorem hit22222 : ReachesPrime 22222 :=
  link [p2, p41, p271] (by decide) (by decide) (by decide) (finish p241271)
private theorem hit32 : ReachesPrime 32 :=
  link [p2, p2, p2, p2, p2] (by decide) (by decide) (by decide) hit22222
private theorem hit3783 : ReachesPrime 3783 :=
  link [p3, p13, p97] (by decide) (by decide) (by decide) (finish p31397)
private theorem hit1743 : ReachesPrime 1743 :=
  link [p3, p7, p83] (by decide) (by decide) (by decide) hit3783
private theorem hit731 : ReachesPrime 731 :=
  link [p17, p43] (by decide) (by decide) (by decide) hit1743
private theorem hit217 : ReachesPrime 217 :=
  link [p7, p31] (by decide) (by decide) (by decide) hit731
private theorem hit34 : ReachesPrime 34 :=
  link [p2, p17] (by decide) (by decide) (by decide) hit217
private theorem hit2233 : ReachesPrime 2233 :=
  link [p7, p11, p29] (by decide) (by decide) (by decide) (finish p71129)
private theorem hit36 : ReachesPrime 36 :=
  link [p2, p2, p3, p3] (by decide) (by decide) (by decide) hit2233
private theorem hit219 : ReachesPrime 219 :=
  link [p3, p73] (by decide) (by decide) (by decide) (finish p373)
private theorem hit38 : ReachesPrime 38 :=
  link [p2, p19] (by decide) (by decide) (by decide) hit219
private theorem hit39 : ReachesPrime 39 :=
  link [p3, p13] (by decide) (by decide) (by decide) (finish p313)
private theorem hit353639502807 : ReachesPrime 353639502807 :=
  link [p3, p31, p41, p92745739] (by decide) (by decide) (by decide) (finish p3314192745739)
private theorem hit80910194019 : ReachesPrime 80910194019 :=
  link [p3, p53639, p502807] (by decide) (by decide) (by decide) hit353639502807
private theorem hit3313147049 : ReachesPrime 3313147049 :=
  link [p809, p1019, p4019] (by decide) (by decide) (by decide) hit80910194019
private theorem hit292675557 : ReachesPrime 292675557 :=
  link [p3, p31, p3147049] (by decide) (by decide) (by decide) hit3313147049
private theorem hit77591153 : ReachesPrime 77591153 :=
  link [p29, p2675557] (by decide) (by decide) (by decide) hit292675557
private theorem hit3333323 : ReachesPrime 3333323 :=
  link [p7, p7, p59, p1153] (by decide) (by decide) (by decide) hit77591153
private theorem hit5589 : ReachesPrime 5589 :=
  link [p3, p3, p3, p3, p3, p23] (by decide) (by decide) (by decide) hit3333323
private theorem hit2225 : ReachesPrime 2225 :=
  link [p5, p5, p89] (by decide) (by decide) (by decide) hit5589
private theorem hit40 : ReachesPrime 40 :=
  link [p2, p2, p2, p5] (by decide) (by decide) (by decide) hit2225
private theorem hit237 : ReachesPrime 237 :=
  link [p3, p79] (by decide) (by decide) (by decide) (finish p379)
private theorem hit42 : ReachesPrime 42 :=
  link [p2, p3, p7] (by decide) (by decide) (by decide) hit237
private theorem hit11607810553 : ReachesPrime 11607810553 :=
  link [p2281, p5088913] (by decide) (by decide) (by decide) (finish p22815088913)
private theorem hit5412062381 : ReachesPrime 5412062381 :=
  link [p11, p607, p810553] (by decide) (by decide) (by decide) hit11607810553
private theorem hit1115748121 : ReachesPrime 1115748121 :=
  link [p541, p2062381] (by decide) (by decide) (by decide) hit5412062381
private theorem hit173229331 : ReachesPrime 173229331 :=
  link [p11, p15748121] (by decide) (by decide) (by decide) hit1115748121
private theorem hit13113227 : ReachesPrime 13113227 :=
  link [p173, p229, p331] (by decide) (by decide) (by decide) hit173229331
private theorem hit333463 : ReachesPrime 333463 :=
  link [p13, p113, p227] (by decide) (by decide) (by decide) hit13113227
private theorem hit31167 : ReachesPrime 31167 :=
  link [p3, p3, p3463] (by decide) (by decide) (by decide) hit333463
private theorem hit2211 : ReachesPrime 2211 :=
  link [p3, p11, p67] (by decide) (by decide) (by decide) hit31167
private theorem hit44 : ReachesPrime 44 :=
  link [p2, p2, p11] (by decide) (by decide) (by decide) hit2211
private theorem hit239727 : ReachesPrime 239727 :=
  link [p3, p41, p1949] (by decide) (by decide) (by decide) (finish p3411949)
private theorem hit173753 : ReachesPrime 173753 :=
  link [p239, p727] (by decide) (by decide) (by decide) hit239727
private theorem hit33337 : ReachesPrime 33337 :=
  link [p17, p37, p53] (by decide) (by decide) (by decide) hit173753
private theorem hit567 : ReachesPrime 567 :=
  link [p3, p3, p3, p3, p7] (by decide) (by decide) (by decide) hit33337
private theorem hit335 : ReachesPrime 335 :=
  link [p5, p67] (by decide) (by decide) (by decide) hit567
private theorem hit45 : ReachesPrime 45 :=
  link [p3, p3, p5] (by decide) (by decide) (by decide) hit335
private theorem hit46 : ReachesPrime 46 :=
  link [p2, p23] (by decide) (by decide) (by decide) (finish p223)
private theorem hit467793678496358995643 : ReachesPrime 467793678496358995643 :=
  link [p61, p61, p79, p1591356884791277] (by decide) (by decide) (by decide) (finish p6161791591356884791277)
private theorem hit314912354898161457127 : ReachesPrime 314912354898161457127 :=
  link [p467, p79367, p8496358995643] (by decide) (by decide) (by decide) hit467793678496358995643
private theorem hit83599633943011938251 : ReachesPrime 83599633943011938251 :=
  link [p31, p49123, p54898161457127] (by decide) (by decide) (by decide) hit314912354898161457127
private theorem hit35957822911130063089 : ReachesPrime 35957822911130063089 :=
  link [p835996339, p43011938251] (by decide) (by decide) (by decide) hit83599633943011938251
private theorem hit2345832952795526741 : ReachesPrime 2345832952795526741 :=
  link [p359, p5782291, p1130063089] (by decide) (by decide) (by decide) hit35957822911130063089
private theorem hit311251223678242069 : ReachesPrime 311251223678242069 :=
  link [p23, p4583, p2952795526741] (by decide) (by decide) (by decide) hit2345832952795526741
private theorem hit33753671034726207 : ReachesPrime 33753671034726207 :=
  link [p3, p11251223678242069] (by decide) (by decide) (by decide) hit311251223678242069
private theorem hit231481703946591 : ReachesPrime 231481703946591 :=
  link [p3, p3, p7, p53, p67, p1034726207] (by decide) (by decide) (by decide) hit33753671034726207
private theorem hit11171098771087 : ReachesPrime 11171098771087 :=
  link [p23, p1481, p7039, p46591] (by decide) (by decide) (by decide) hit231481703946591
private theorem hit19431093517 : ReachesPrime 19431093517 :=
  link [p11, p17, p109, p877, p1087] (by decide) (by decide) (by decide) hit11171098771087
private theorem hit313199401 : ReachesPrime 313199401 :=
  link [p19, p43, p109, p3517] (by decide) (by decide) (by decide) hit19431093517
private theorem hit3112161 : ReachesPrime 3112161 :=
  link [p3, p13, p199, p401] (by decide) (by decide) (by decide) hit313199401
private theorem hit71313 : ReachesPrime 71313 :=
  link [p3, p11, p2161] (by decide) (by decide) (by decide) hit3112161
private theorem hit22223 : ReachesPrime 22223 :=
  link [p71, p313] (by decide) (by decide) (by decide) hit71313
private theorem hit48 : ReachesPrime 48 :=
  link [p2, p2, p2, p2, p3] (by decide) (by decide) (by decide) hit22223

private theorem covers : OMA.R_mo_437727_R1.H1 := by
  intro x hx hmax
  interval_cases x
  · exact (finish p2)
  · exact (finish p3)
  · exact hit4
  · exact (finish p5)
  · exact hit6
  · exact (finish p7)
  · exact hit8
  · exact hit9
  · exact hit10
  · exact (finish p11)
  · exact hit12
  · exact (finish p13)
  · exact hit14
  · exact hit15
  · exact hit16
  · exact (finish p17)
  · exact hit18
  · exact (finish p19)
  · exact hit20
  · exact hit21
  · exact hit22
  · exact (finish p23)
  · exact hit24
  · exact hit25
  · exact hit26
  · exact hit27
  · exact hit28
  · exact (finish p29)
  · exact hit30
  · exact (finish p31)
  · exact hit32
  · exact hit33
  · exact hit34
  · exact hit35
  · exact hit36
  · exact (finish p37)
  · exact hit38
  · exact hit39
  · exact hit40
  · exact (finish p41)
  · exact hit42
  · exact (finish p43)
  · exact hit44
  · exact hit45
  · exact hit46
  · exact (finish p47)
  · exact hit48

end HomePrime48

theorem OMA.solution : OMA.R_mo_437727_R1.H1 := HomePrime48.covers
