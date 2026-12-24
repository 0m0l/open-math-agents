import OMAStatements.S_hexacyclic_systems_maximal_matchings

-- Problem: Which ring of fused benzene units has the fewest maximal matchings?
-- Upstream: statements/hexacyclic-systems-maximal-matchings.lean (declaration OMA.S_hexacyclic_systems_maximal_matchings.main)
-- Credit: @SpicyTrading

/-!
The conjecture is true: for every `h ≥ 6` and every word `w`, `ζ(F_{β⋯β}) ≤ ζ(F_w) ≤ ζ(F_{α⋯α})`.

Proof outline.
1. A maximal matching gives each rung `u i v i` one of nine states: the rung is in the matching, or each of `u i`, `v i`
   is matched along `C i`, matched along `C (i+1)` or unmatched, and not both are unmatched. The states determine the
   matching, and a sequence of states comes from a maximal matching exactly when consecutive states fit the type of the
   hexagon between them (`T`). So `ζ(F_w)` is the number of closed walks (`zeta_walks`), which is the trace of a product
   of three fixed 9 x 9 matrices with entries 0 and 1 (`card_closed`).
2. Let `a = 4.0192...` and `b = 3.8106...` be the Perron roots of the matrices of `α` and `β`. The lower bound uses a
   table `U` with one positive vector for each block of five letters, such that `M_l U_p ≥ b U_q` for every letter `l` and
   every block `p`, where `q` is the block `l p` without its last letter (`stepB`, `UB_step`). The vector of the block `βββββ` is the
   Perron eigenvector, and so is that of `γγγγγ` after the two sides of the ring are exchanged. So the product of the
   matrices of a word grows at least like `b ^ h`. Together with start values for the last seven letters (`startB`, `finB`)
   this gives `tr ≥ 11705.118 b ^ (h - 7)` for each word that ends with `α` or `βγ` (`tr_lower`). For `β⋯β` the
   trace is smaller than that (`tr_beta`). Each word other than `β⋯β` and `γ⋯γ` ends with `α` or `βγ` after a rotation.
   The case `h = 6` is a computation (`six_ok`).
3. The upper bound is the same with blocks of three letters: a word that ends with `β` or `γ` has
   `tr ≤ 3918.47 a ^ (h - 6)` (`tr_upper`), and the trace of `α⋯α` is larger (`tr_alpha`).
All tables consist of natural numbers, and the kernel checks the inequalities between them.
-/

namespace Hexa

open OMA.S_hexacyclic_systems_maximal_matchings
open HexType

/-! ### The transfer matrices -/

/-- The transfer matrix of a hexagon, applied to a vector. The nine states are listed at `stE`. -/
def act {R : Type} [Add R] : HexType → (Fin 9 → R) → Fin 9 → R
  | α, x => ![x 0 + x 1 + x 2 + x 4 + x 5, x 0 + x 1 + x 2 + x 4 + x 5, x 0 + x 2 + x 3 + x 5 + x 6, x 1 + x 4, x 0 + x 4 + x 5 + x 7 + x 8, x 0 + x 5 + x 6 + x 8, x 4 + x 7, x 1 + x 2, x 2 + x 3]
  | β, x => ![x 0 + x 4 + x 5 + x 6 + x 7 + x 8, x 0 + x 4 + x 5 + x 6 + x 7 + x 8, x 0 + x 4 + x 5 + x 7 + x 8, x 0 + x 5 + x 6 + x 8, x 1 + x 2 + x 3, x 1 + x 2, x 2 + x 3, x 0 + x 4 + x 5 + x 6, x 0 + x 4 + x 5]
  | γ, x => ![x 0 + x 2 + x 3 + x 5 + x 6 + x 8, x 0 + x 2 + x 3 + x 5 + x 6 + x 8, x 1 + x 4 + x 7, x 0 + x 2 + x 5 + x 8, x 0 + x 2 + x 3 + x 5 + x 6, x 1 + x 4, x 0 + x 2 + x 5, x 0 + x 5 + x 6 + x 8, x 4 + x 7]

/-- The product of the transfer matrices of a word, applied to a vector. -/
def walk {R : Type} [Add R] (w : List HexType) (e : Fin 9 → R) : Fin 9 → R := w.foldr act e

/-- The unit vectors. -/
def e9 (R : Type) [Zero R] [One R] (j : Fin 9) : Fin 9 → R := fun i => if i = j then 1 else 0

/-- The trace of the product of the transfer matrices of a word. -/
def tr (w : List HexType) : ℕ := ∑ j, walk w (e9 ℕ j) j

lemma act_mono {x y : Fin 9 → ℝ} (h : ∀ i, x i ≤ y i) (l : HexType) (i : Fin 9) : act l x i ≤ act l y i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8
  cases l <;> fin_cases i <;> simp [act] <;> linarith

lemma act_smul (c : ℝ) (x : Fin 9 → ℝ) (l : HexType) (i : Fin 9) : act l (fun k => c * x k) i = c * act l x i := by
  cases l <;> fin_cases i <;> simp [act] <;> ring

lemma act_cast (x : Fin 9 → ℕ) (l : HexType) : (fun i => ((act l x i : ℕ) : ℝ)) = act l (fun i => (x i : ℝ)) := by
  funext i
  cases l <;> fin_cases i <;> simp [act]

lemma walk_cast (w : List HexType) (x : Fin 9 → ℕ) :
    (fun i => ((walk w x i : ℕ) : ℝ)) = walk w (fun i => (x i : ℝ)) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change (fun i => ((act l (walk w x) i : ℕ) : ℝ)) = act l (walk w (fun i => (x i : ℝ)))
    rw [act_cast, ih]

lemma walk_append {R : Type} [Add R] (w z : List HexType) (e : Fin 9 → R) : walk (w ++ z) e = walk w (walk z e) := by
  simp [walk]

lemma e9_cast (j : Fin 9) : (fun i => ((e9 ℕ j i : ℕ) : ℝ)) = e9 ℝ j := by
  funext i; simp [e9]

lemma tr_cast (w : List HexType) : (tr w : ℝ) = ∑ j, walk w (e9 ℝ j) j := by
  simp only [tr, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (walk_cast w (e9 ℕ j)) j
  rw [e9_cast] at this
  exact this

/-! ### Vectors of nine natural numbers, for the kernel -/

structure V9 where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ)

namespace V9

def f (v : V9) : Fin 9 → ℝ := ![v.a0, v.a1, v.a2, v.a3, v.a4, v.a5, v.a6, v.a7, v.a8]

def le (u v : V9) : Bool :=
  Nat.ble u.a0 v.a0 && Nat.ble u.a1 v.a1 && Nat.ble u.a2 v.a2 && Nat.ble u.a3 v.a3 && Nat.ble u.a4 v.a4 &&
    Nat.ble u.a5 v.a5 && Nat.ble u.a6 v.a6 && Nat.ble u.a7 v.a7 && Nat.ble u.a8 v.a8

def smul (c : ℕ) (v : V9) : V9 :=
  ⟨c * v.a0, c * v.a1, c * v.a2, c * v.a3, c * v.a4, c * v.a5, c * v.a6, c * v.a7, c * v.a8⟩

def dot (u v : V9) : ℕ :=
  u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3 + u.a4 * v.a4 + u.a5 * v.a5 + u.a6 * v.a6 + u.a7 * v.a7 +
    u.a8 * v.a8

def get (v : V9) (i : Fin 9) : ℕ := ![v.a0, v.a1, v.a2, v.a3, v.a4, v.a5, v.a6, v.a7, v.a8] i

/-- The transfer matrix of a hexagon, applied to a vector. -/
def act : HexType → V9 → V9
  | α, x => ⟨x.a0 + x.a1 + x.a2 + x.a4 + x.a5, x.a0 + x.a1 + x.a2 + x.a4 + x.a5, x.a0 + x.a2 + x.a3 + x.a5 + x.a6, x.a1 + x.a4, x.a0 + x.a4 + x.a5 + x.a7 + x.a8, x.a0 + x.a5 + x.a6 + x.a8, x.a4 + x.a7, x.a1 + x.a2, x.a2 + x.a3⟩
  | β, x => ⟨x.a0 + x.a4 + x.a5 + x.a6 + x.a7 + x.a8, x.a0 + x.a4 + x.a5 + x.a6 + x.a7 + x.a8, x.a0 + x.a4 + x.a5 + x.a7 + x.a8, x.a0 + x.a5 + x.a6 + x.a8, x.a1 + x.a2 + x.a3, x.a1 + x.a2, x.a2 + x.a3, x.a0 + x.a4 + x.a5 + x.a6, x.a0 + x.a4 + x.a5⟩
  | γ, x => ⟨x.a0 + x.a2 + x.a3 + x.a5 + x.a6 + x.a8, x.a0 + x.a2 + x.a3 + x.a5 + x.a6 + x.a8, x.a1 + x.a4 + x.a7, x.a0 + x.a2 + x.a5 + x.a8, x.a0 + x.a2 + x.a3 + x.a5 + x.a6, x.a1 + x.a4, x.a0 + x.a2 + x.a5, x.a0 + x.a5 + x.a6 + x.a8, x.a4 + x.a7⟩

def walk (w : List HexType) (e : V9) : V9 := w.foldr act e

def e (j : Fin 9) : V9 :=
  ![⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩] j

lemma f_apply (v : V9) (i : Fin 9) : v.f i = v.get i := by
  fin_cases i <;> rfl

lemma f_nonneg (v : V9) (i : Fin 9) : 0 ≤ v.f i := by
  rw [f_apply]; positivity

lemma le_f {u v : V9} (h : le u v = true) (i : Fin 9) : u.f i ≤ v.f i := by
  simp only [le, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  fin_cases i <;> simpa [f]

lemma smul_f (c : ℕ) (v : V9) (i : Fin 9) : (smul c v).f i = c * v.f i := by
  fin_cases i <;> simp [f, smul]

lemma act_f (l : HexType) (v : V9) : (act l v).f = Hexa.act l v.f := by
  funext i
  cases l <;> fin_cases i <;> simp [f, act, Hexa.act]

lemma walk_f (w : List HexType) (v : V9) : (walk w v).f = Hexa.walk w v.f := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change (act l (walk w v)).f = Hexa.act l (Hexa.walk w v.f)
    rw [act_f, ih]

lemma e_f (j : Fin 9) : (e j).f = e9 ℝ j := by
  funext i
  fin_cases j <;> fin_cases i <;> simp [e, f, e9]

lemma dot_f (u v : V9) : (dot u v : ℝ) = ∑ j, u.f j * v.f j := by
  simp [dot, f, Fin.sum_univ_succ]; ring

end V9

/-- The list of all indices. -/
def nine : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]

lemma mem_nine (j : Fin 9) : j ∈ nine := by fin_cases j <;> simp [nine]

/-- All words of a given length. -/
def words : ℕ → List (List HexType)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun p => [α :: p, β :: p, γ :: p]

lemma mem_words (p : List HexType) : p ∈ words p.length := by
  induction p with
  | nil => simp [words]
  | cons l p ih =>
    simp only [List.length_cons, words, List.mem_flatMap]
    exact ⟨p, ih, by cases l <;> simp⟩

lemma mem_words' {p : List HexType} {n : ℕ} (h : p.length = n) : p ∈ words n := h ▸ mem_words p

/-- Ternary trees of vectors, read along the first letters of a word. -/
inductive Tr
  | l (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ)
  | n (a b c : Tr)

def Tr.get : Tr → List HexType → V9
  | .l a0 a1 a2 a3 a4 a5 a6 a7 a8, _ => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  | .n _ _ _, [] => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .n a _ _, α :: w => a.get w
  | .n _ b _, β :: w => b.get w
  | .n _ _ c, γ :: w => c.get w

/-! ### The data: potentials and start values -/

/-- Lower bounds for the potential of the words that start with a given block of five letters. -/
def tB : Tr :=
  .n
  (.n
   (.n
    (.n
     (.n (.l 1453 1453 1084 631 1084 763 426 631 426) (.l 1379 1379 1030 599 1027 724 404 598 404) (.l 1379 1379 1027 598 1030 724 404 599 404))
     (.n (.l 1329 1329 992 581 990 701 391 570 384) (.l 1308 1308 973 570 978 689 386 563 378) (.l 1313 1313 980 574 980 693 388 563 380))
     (.n (.l 1329 1329 990 570 992 701 384 581 391) (.l 1313 1313 980 563 980 693 380 574 388) (.l 1308 1308 978 563 973 689 378 570 386)))
    (.n
     (.n (.l 1317 1317 974 571 1016 712 409 555 375) (.l 1256 1256 927 544 971 679 391 531 359) (.l 1250 1250 925 542 965 676 390 526 357))
     (.n (.l 1266 1266 941 540 973 683 383 549 373) (.l 1231 1231 916 526 943 664 373 529 360) (.l 1246 1246 927 532 954 671 376 539 366))
     (.n (.l 1255 1255 935 544 970 680 392 534 364) (.l 1240 1240 922 538 959 672 387 526 358) (.l 1233 1233 915 534 955 668 385 525 356)))
    (.n
     (.n (.l 1317 1317 1016 555 974 712 375 571 409) (.l 1250 1250 965 526 925 676 357 542 390) (.l 1256 1256 971 531 927 679 359 544 391))
     (.n (.l 1255 1255 970 534 935 680 364 544 392) (.l 1233 1233 955 525 915 668 356 534 385) (.l 1240 1240 959 526 922 672 358 538 387))
     (.n (.l 1266 1266 973 549 941 683 373 540 383) (.l 1246 1246 954 539 927 671 366 532 376) (.l 1231 1231 943 529 916 664 360 526 373))))
   (.n
    (.n
     (.n (.l 1214 1214 1018 492 1084 763 426 565 459) (.l 1152 1152 966 466 1030 724 404 538 437) (.l 1151 1151 967 466 1027 724 404 535 436))
     (.n (.l 1119 1119 942 448 992 701 384 532 430) (.l 1100 1100 927 442 973 689 378 519 421) (.l 1109 1109 933 445 980 693 380 526 425))
     (.n (.l 1104 1104 935 448 990 701 391 513 420) (.l 1094 1094 925 445 981 693 388 509 415) (.l 1089 1089 919 442 978 689 386 509 414)))
    (.n
     (.n (.l 1189 1189 1010 483 973 712 375 565 459) (.l 1134 1134 963 462 928 679 359 535 436) (.l 1133 1133 961 461 925 676 357 538 437))
     (.n (.l 1114 1114 947 459 941 682 373 513 420) (.l 1092 1092 927 448 916 664 360 509 415) (.l 1096 1096 931 450 927 671 366 509 415))
     (.n (.l 1138 1138 960 466 935 680 364 533 430) (.l 1123 1123 947 458 922 672 358 526 425) (.l 1113 1113 941 456 915 668 356 519 421)))
    (.n
     (.n (.l 1164 1164 976 483 1016 712 409 558 443) (.l 1108 1108 928 461 965 676 390 530 421) (.l 1112 1112 930 462 971 679 391 534 424))
     (.n (.l 1118 1118 932 466 970 680 392 531 420) (.l 1096 1096 912 456 955 668 385 523 413) (.l 1101 1101 919 459 959 672 387 523 414))
     (.n (.l 1125 1125 936 459 973 683 383 544 429) (.l 1103 1103 921 450 954 671 376 532 422) (.l 1092 1092 912 448 943 663 374 526 417))))
   (.n
    (.n
     (.n (.l 1214 1214 1084 565 1018 763 459 492 426) (.l 1151 1151 1027 535 967 724 436 466 404) (.l 1152 1152 1030 538 966 724 437 466 404))
     (.n (.l 1104 1104 990 513 935 701 420 448 391) (.l 1089 1089 978 509 919 689 414 442 386) (.l 1094 1094 981 509 925 693 415 445 388))
     (.n (.l 1119 1119 992 532 942 701 430 448 384) (.l 1109 1109 980 526 933 693 425 445 380) (.l 1100 1100 973 519 927 689 421 442 378)))
    (.n
     (.n (.l 1164 1164 1016 558 976 712 443 483 409) (.l 1112 1112 971 534 930 679 424 462 391) (.l 1108 1108 965 530 928 676 421 461 390))
     (.n (.l 1125 1125 973 544 936 683 429 459 383) (.l 1092 1092 943 526 912 663 417 448 374) (.l 1103 1103 954 532 921 671 422 450 376))
     (.n (.l 1118 1118 970 531 932 680 420 466 392) (.l 1101 1101 959 523 919 672 414 459 387) (.l 1096 1096 955 523 912 668 413 456 385)))
    (.n
     (.n (.l 1189 1189 973 565 1010 712 459 483 375) (.l 1133 1133 925 538 961 676 437 461 357) (.l 1134 1134 928 535 963 679 436 462 359))
     (.n (.l 1138 1138 935 533 960 680 430 466 364) (.l 1113 1113 915 519 941 668 421 456 356) (.l 1123 1123 922 526 947 672 425 458 358))
     (.n (.l 1114 1114 941 513 947 682 420 459 373) (.l 1096 1096 927 509 931 671 415 450 366) (.l 1092 1092 916 509 927 664 415 448 360)))))
  (.n
   (.n
    (.n
     (.n (.l 1190 1190 1084 763 788 631 426 927 821) (.l 1128 1128 1027 724 748 598 404 882 780) (.l 1129 1129 1030 724 747 599 404 878 779))
     (.n (.l 1092 1092 990 701 713 570 384 861 758) (.l 1075 1075 978 689 701 563 378 842 744) (.l 1081 1081 980 693 703 563 380 850 749))
     (.n (.l 1086 1086 992 701 719 581 391 841 748) (.l 1073 1073 980 693 711 574 388 832 738) (.l 1068 1068 973 689 709 570 386 832 737)))
    (.n
     (.n (.l 1122 1122 1016 712 678 555 375 867 761) (.l 1070 1070 971 679 647 531 359 824 724) (.l 1066 1066 965 676 642 526 357 824 723))
     (.n (.l 1067 1067 973 683 670 549 373 811 717) (.l 1038 1038 943 664 647 529 360 795 701) (.l 1047 1047 954 671 658 539 366 800 707))
     (.n (.l 1073 1073 970 680 655 534 364 823 721) (.l 1060 1060 959 672 646 526 358 814 713) (.l 1053 1053 955 668 643 525 356 806 708)))
    (.n
     (.n (.l 1088 1088 974 712 711 571 409 860 745) (.l 1033 1033 925 676 676 542 390 816 707) (.l 1038 1038 927 679 680 544 391 823 712))
     (.n (.l 1045 1045 935 680 683 544 392 822 711) (.l 1025 1025 915 668 672 534 385 809 699) (.l 1031 1031 922 672 675 538 387 810 702))
     (.n (.l 1056 1056 941 683 681 540 383 841 726) (.l 1037 1037 927 671 668 532 376 824 714) (.l 1025 1025 916 664 660 526 373 812 704))))
   (.n
    (.n
     (.n (.l 1190 1190 1084 763 755 565 459 755 649) (.l 1129 1129 1030 724 719 538 437 713 613) (.l 1128 1128 1027 724 716 535 436 717 615))
     (.n (.l 1085 1085 992 701 710 532 430 679 586) (.l 1068 1068 973 689 694 519 421 675 581) (.l 1073 1073 980 693 702 526 425 676 582))
     (.n (.l 1092 1092 990 701 691 513 420 693 590) (.l 1082 1082 981 693 684 509 415 686 585) (.l 1075 1075 978 689 683 509 414 678 580)))
    (.n
     (.n (.l 1088 1088 973 712 755 565 459 738 624) (.l 1038 1038 928 679 716 535 436 709 598) (.l 1033 1033 925 676 719 538 437 703 594))
     (.n (.l 1055 1055 941 682 691 513 420 715 600) (.l 1026 1026 917 665 684 510 415 691 582) (.l 1037 1037 927 671 684 509 415 697 587))
     (.n (.l 1045 1045 935 680 710 533 430 716 605) (.l 1031 1031 922 672 702 526 425 704 596) (.l 1025 1025 915 668 693 519 421 703 594)))
    (.n
     (.n (.l 1122 1122 1016 712 748 558 443 712 606) (.l 1067 1067 965 676 711 530 421 678 577) (.l 1070 1070 971 679 715 534 424 677 578))
     (.n (.l 1073 1073 970 680 709 531 420 689 587) (.l 1053 1053 955 668 696 523 413 671 573) (.l 1060 1060 959 672 698 523 414 679 578))
     (.n (.l 1067 1067 973 683 721 544 429 674 580) (.l 1047 1047 954 671 708 532 422 663 570) (.l 1038 1038 943 663 700 526 417 660 566))))
   (.n
    (.n
     (.n (.l 1223 1223 1018 763 722 492 426 927 722) (.l 1160 1160 967 724 684 466 404 878 685) (.l 1161 1161 966 724 687 466 404 881 686))
     (.n (.l 1121 1121 935 701 662 448 391 841 656) (.l 1104 1104 919 689 655 442 386 832 647) (.l 1109 1109 925 693 657 445 388 832 649))
     (.n (.l 1131 1131 942 701 664 448 384 860 671) (.l 1119 1119 933 693 656 445 380 850 664) (.l 1111 1111 927 689 650 442 378 842 658)))
    (.n
     (.n (.l 1156 1156 976 712 714 483 409 860 680) (.l 1103 1103 930 679 683 462 391 823 650) (.l 1098 1098 928 676 679 461 390 816 646))
     (.n (.l 1112 1112 936 683 676 459 383 841 665) (.l 1081 1081 912 663 657 448 374 812 643) (.l 1093 1093 921 671 662 450 376 824 652))
     (.n (.l 1101 1101 932 680 680 466 392 822 652) (.l 1086 1086 919 672 671 459 387 810 642) (.l 1081 1081 912 668 669 456 385 809 640)))
    (.n
     (.n (.l 1171 1171 1010 712 672 483 375 867 705) (.l 1113 1113 961 676 639 461 357 824 672) (.l 1115 1115 963 679 639 462 359 824 671))
     (.n (.l 1111 1111 960 680 644 466 364 823 672) (.l 1089 1089 941 668 629 456 356 806 657) (.l 1098 1098 947 672 635 458 358 814 664))
     (.n (.l 1102 1102 947 682 644 459 373 810 655) (.l 1086 1086 931 671 635 450 366 801 645) (.l 1079 1079 927 664 630 448 360 796 643)))))
  (.n
   (.n
    (.n
     (.n (.l 1190 1190 788 927 1084 631 821 763 426) (.l 1129 1129 747 878 1030 599 779 724 404) (.l 1128 1128 748 882 1027 598 780 724 404))
     (.n (.l 1086 1086 719 841 992 581 748 701 391) (.l 1068 1068 709 832 973 570 737 689 386) (.l 1073 1073 711 832 980 574 738 693 388))
     (.n (.l 1092 1092 713 861 990 570 758 701 384) (.l 1081 1081 703 850 980 563 749 693 380) (.l 1075 1075 701 842 978 563 744 689 378)))
    (.n
     (.n (.l 1088 1088 711 860 974 571 745 712 409) (.l 1038 1038 680 823 927 544 712 679 391) (.l 1033 1033 676 816 925 542 707 676 390))
     (.n (.l 1056 1056 681 841 941 540 726 683 383) (.l 1025 1025 660 812 916 526 704 664 373) (.l 1037 1037 668 824 927 532 714 671 376))
     (.n (.l 1045 1045 683 822 935 544 711 680 392) (.l 1031 1031 675 810 922 538 702 672 387) (.l 1025 1025 672 809 915 534 699 668 385)))
    (.n
     (.n (.l 1122 1122 678 867 1016 555 761 712 375) (.l 1066 1066 642 824 965 526 723 676 357) (.l 1070 1070 647 824 971 531 724 679 359))
     (.n (.l 1073 1073 655 823 970 534 721 680 364) (.l 1053 1053 643 806 955 525 708 668 356) (.l 1060 1060 646 814 959 526 713 672 358))
     (.n (.l 1067 1067 670 811 973 549 717 683 373) (.l 1047 1047 658 800 954 539 707 671 366) (.l 1038 1038 647 795 943 529 701 664 360))))
   (.n
    (.n
     (.n (.l 1223 1223 722 927 1018 492 722 763 426) (.l 1161 1161 687 881 966 466 686 724 404) (.l 1160 1160 684 878 967 466 685 724 404))
     (.n (.l 1131 1131 664 860 942 448 671 701 384) (.l 1111 1111 650 842 927 442 658 689 378) (.l 1119 1119 656 850 933 445 664 693 380))
     (.n (.l 1121 1121 662 841 935 448 656 701 391) (.l 1109 1109 657 832 925 445 649 693 388) (.l 1104 1104 655 832 919 442 647 689 386)))
    (.n
     (.n (.l 1171 1171 672 867 1010 483 705 712 375) (.l 1115 1115 639 824 963 462 671 679 359) (.l 1113 1113 639 824 961 461 672 676 357))
     (.n (.l 1102 1102 644 810 947 459 655 682 373) (.l 1079 1079 630 796 927 448 643 664 360) (.l 1086 1086 635 801 931 450 645 671 366))
     (.n (.l 1111 1111 644 823 960 466 672 680 364) (.l 1098 1098 635 814 947 458 664 672 358) (.l 1089 1089 629 806 941 456 657 668 356)))
    (.n
     (.n (.l 1156 1156 714 860 976 483 680 712 409) (.l 1098 1098 679 816 928 461 646 676 390) (.l 1103 1103 683 823 930 462 650 679 391))
     (.n (.l 1101 1101 680 822 932 466 652 680 392) (.l 1081 1081 669 809 912 456 640 668 385) (.l 1086 1086 671 810 919 459 642 672 387))
     (.n (.l 1112 1112 676 841 936 459 665 683 383) (.l 1093 1093 662 824 921 450 652 671 376) (.l 1081 1081 657 812 912 448 643 663 374))))
   (.n
    (.n
     (.n (.l 1190 1190 755 755 1084 565 649 763 459) (.l 1128 1128 716 717 1027 535 615 724 436) (.l 1129 1129 719 713 1030 538 613 724 437))
     (.n (.l 1092 1092 691 693 990 513 590 701 420) (.l 1075 1075 683 678 978 509 580 689 414) (.l 1082 1082 684 686 981 509 585 693 415))
     (.n (.l 1085 1085 710 679 992 532 586 701 430) (.l 1073 1073 702 676 980 526 582 693 425) (.l 1068 1068 694 675 973 519 581 689 421)))
    (.n
     (.n (.l 1122 1122 748 712 1016 558 606 712 443) (.l 1070 1070 715 677 971 534 578 679 424) (.l 1067 1067 711 678 965 530 577 676 421))
     (.n (.l 1067 1067 721 674 973 544 580 683 429) (.l 1038 1038 700 660 943 526 566 663 417) (.l 1047 1047 708 663 954 532 570 671 422))
     (.n (.l 1073 1073 709 689 970 531 587 680 420) (.l 1060 1060 698 679 959 523 578 672 414) (.l 1053 1053 696 671 955 523 573 668 413)))
    (.n
     (.n (.l 1088 1088 755 738 973 565 624 712 459) (.l 1033 1033 719 703 925 538 594 676 437) (.l 1038 1038 716 709 928 535 598 679 436))
     (.n (.l 1045 1045 710 716 935 533 605 680 430) (.l 1025 1025 693 703 915 519 594 668 421) (.l 1031 1031 702 704 922 526 596 672 425))
     (.n (.l 1055 1055 691 715 941 513 600 682 420) (.l 1037 1037 684 697 927 509 587 671 415) (.l 1026 1026 684 691 917 510 582 665 415)))))

/-- Start values for the last four letters of a word (zero when they are not used). -/
def cB : Tr :=
  .n
  (.n
   (.n
    (.n (.l 3170 1667 2361 924 2361 3170 1374 924 1374) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2644 1667 2361 924 2219 2644 1072 1000 1228) (.l 0 0 0 0 0 0 0 0 0) (.l 2669 1072 2219 1571 1572 2669 2019 924 1667))
    (.n (.l 2644 1667 2219 1000 2361 2644 1228 924 1072) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0)))
   (.n
    (.n (.l 3017 1635 2328 938 2236 3017 1310 860 1266) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2734 1635 2236 860 2325 2734 1113 1049 1284) (.l 0 0 0 0 0 0 0 0 0) (.l 2695 1113 2325 1619 1541 2695 1988 860 1635))
    (.n (.l 2675 1635 2243 1016 2328 2675 1276 938 1113) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0)))
   (.n
    (.n (.l 3017 1635 2236 860 2328 3017 1266 938 1310) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2675 1635 2328 938 2243 2675 1113 1016 1276) (.l 0 0 0 0 0 0 0 0 0) (.l 2653 1113 2243 1558 1640 2653 1964 938 1635))
    (.n (.l 2734 1635 2325 1049 2236 2734 1284 860 1113) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))))
  (.n
   (.n
    (.n (.l 3163 1669 2360 929 2349 3163 1378 910 1356) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2659 1669 2349 910 2242 2659 1068 1015 1246) (.l 0 0 0 0 0 0 0 0 0) (.l 2685 1068 2242 1588 1568 2685 2030 910 1669))
    (.n (.l 2630 1669 2220 996 2360 2630 1219 929 1068) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0)))
   (.n
    (.n (.l 3030 1638 2326 919 2255 3030 1302 881 1291) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2691 1638 2255 881 2288 2691 1106 1011 1235) (.l 0 0 0 0 0 0 0 0 0) (.l 2661 1106 2288 1580 1551 2661 1956 881 1638))
    (.n (.l 2693 1638 2256 1028 2326 2693 1293 919 1106) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0)))
   (.n
    (.n (.l 3023 1641 2248 871 2336 3023 1280 940 1308) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2688 1641 2336 940 2239 2688 1120 1009 1271) (.l 0 0 0 0 0 0 0 0 0) (.l 2650 1120 2239 1564 1634 2650 1971 940 1641))
    (.n (.l 2736 1641 2310 1033 2248 2736 1273 871 1120) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))))
  (.n
   (.n
    (.n (.l 3163 1669 2349 910 2360 3163 1356 929 1378) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2630 1669 2360 929 2220 2630 1068 996 1219) (.l 0 0 0 0 0 0 0 0 0) (.l 2669 1068 2220 1557 1580 2669 2001 929 1669))
    (.n (.l 2659 1669 2242 1015 2349 2659 1246 910 1068) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0)))
   (.n
    (.n (.l 3023 1641 2336 940 2248 3023 1308 871 1280) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2736 1641 2248 871 2310 2736 1120 1033 1273) (.l 0 0 0 0 0 0 0 0 0) (.l 2677 1120 2310 1612 1541 2677 1980 871 1641))
    (.n (.l 2688 1641 2239 1009 2336 2688 1271 940 1120) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0)))
   (.n
    (.n (.l 3030 1638 2255 881 2326 3030 1291 919 1302) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))
    (.n (.l 2693 1638 2326 919 2256 2693 1106 1028 1293) (.l 0 0 0 0 0 0 0 0 0) (.l 2667 1106 2256 1580 1618 2667 1991 919 1638))
    (.n (.l 2691 1638 2288 1011 2255 2691 1235 881 1106) (.l 0 0 0 0 0 0 0 0 0) (.l 0 0 0 0 0 0 0 0 0))))

/-- Upper bounds for the potential of the words that start with a given block of three letters. -/
def tA : Tr :=
  .n
  (.n
   (.n (.l 297 297 222 130 222 157 88 130 88) (.l 273 273 202 119 211 148 85 115 78) (.l 273 273 211 115 202 148 78 119 85))
   (.n (.l 251 251 210 102 224 158 88 117 95) (.l 247 247 209 101 202 148 78 117 96) (.l 241 241 202 100 210 148 85 115 92))
   (.n (.l 251 251 224 117 210 158 95 102 88) (.l 241 241 210 115 202 148 92 100 85) (.l 247 247 202 117 209 148 96 101 78)))
  (.n
   (.n (.l 245 245 223 157 162 130 88 191 169) (.l 233 233 211 148 141 115 78 180 158) (.l 225 225 202 148 148 119 85 178 155))
   (.n (.l 246 246 224 158 156 117 95 156 134) (.l 225 225 202 148 157 117 96 153 130) (.l 232 232 210 148 155 115 92 148 126))
   (.n (.l 252 252 210 158 149 102 88 191 149) (.l 239 239 202 148 148 100 85 178 141) (.l 243 243 209 148 139 101 78 180 147)))
  (.n
   (.n (.l 245 245 162 191 223 130 169 157 88) (.l 225 225 148 178 202 119 155 148 85) (.l 233 233 141 180 211 115 158 148 78))
   (.n (.l 252 252 149 191 210 102 149 158 88) (.l 243 243 139 180 209 101 147 148 78) (.l 239 239 148 178 202 100 141 148 85))
   (.n (.l 246 246 156 156 224 117 134 158 95) (.l 232 232 155 148 210 115 126 148 92) (.l 225 225 157 153 202 117 130 148 96)))

/-- Start values for the last two letters of a word (zero when they are not used). -/
def cA : Tr :=
  .n
  (.n (.l 0 0 0 0 0 0 0 0 0) (.l 320 171 213 117 291 320 204 221 250) (.l 320 171 291 221 213 320 250 117 204))
  (.n (.l 0 0 0 0 0 0 0 0 0) (.l 320 161 213 127 291 320 204 180 215) (.l 328 136 280 197 200 328 250 117 204))
  (.n (.l 0 0 0 0 0 0 0 0 0) (.l 328 136 200 117 280 328 204 197 250) (.l 320 161 291 180 213 320 215 127 204))

def isA (p : List HexType) : Bool := match p with
  | [α, α, α] => true
  | _ => false

def isB (p : List HexType) : Bool := match p with
  | [β, β, β, β, β] => true
  | _ => false

def isC (p : List HexType) : Bool := match p with
  | [γ, γ, γ, γ, γ] => true
  | _ => false

def upA (p : List HexType) : V9 := tA.get p
def loA (p : List HexType) : V9 := bif isA p then ⟨296, 296, 221, 129, 221, 156, 87, 129, 87⟩ else tA.get p
def loB (p : List HexType) : V9 := tB.get p
def upB (p : List HexType) : V9 :=
  bif isB p then ⟨1027, 1027, 918, 666, 685, 511, 416, 692, 583⟩ else bif isC p then ⟨1027, 1027, 685, 692, 918, 511, 583, 666, 416⟩ else tB.get p

def isLetter : HexType → ℕ → Bool
  | α, 0 => true
  | β, 1 => true
  | γ, 2 => true
  | _, _ => false

def abc : List HexType := [α, β, γ]

/-- `M_l U_p ≤ r U_{lp}` for the upper potential, with `r ≥ 4.01923376`. -/
def stepA : Bool := (words 3).all fun p => abc.all fun l =>
  (isA p && isLetter l 0) ||
    V9.le (V9.smul 100000000 (V9.act l (upA p))) (V9.smul 401923376 (loA ((l :: p).take 3)))

/-- `M_l U_p ≥ r U_{lp}` for the lower potential, with `r ≤ 3.81062698`. -/
def stepB : Bool := (words 5).all fun p => abc.all fun l =>
  (isB p && isLetter l 1) || (isC p && isLetter l 2) ||
    V9.le (V9.smul 381062698 (upB ((l :: p).take 5))) (V9.smul 100000000 (V9.act l (loB p)))

/-- The last four letters end with `α` or with `βγ`. -/
def endB : List HexType → Bool
  | [_, _, _, α] => true
  | [_, _, β, γ] => true
  | _ => false

/-- The last two letters end with `β` or `γ`. -/
def endA : List HexType → Bool
  | [_, β] => true
  | [_, γ] => true
  | _ => false

def startB : Bool := (words 4).all fun t => !endB t || ((words 3).all fun p => nine.all fun j =>
  V9.le (V9.smul ((cB.get t).get j) (upB ((p ++ t).take 5))) (V9.smul 1000 (V9.walk p (V9.walk t (V9.e j)))))

def startA : Bool := (words 2).all fun t => !endA t || ((words 4).all fun p => nine.all fun j =>
  V9.le (V9.smul 100 (V9.walk p (V9.walk t (V9.e j)))) (V9.smul ((cA.get t).get j) (loA ((p ++ t).take 3))))

def finB : Bool := (words 4).all fun t => !endB t || ((words 5).all fun p => Nat.ble 11705118 (V9.dot (cB.get t) (loB p)))

def finA : Bool := (words 2).all fun t => !endA t || ((words 3).all fun p => Nat.ble (V9.dot (cA.get t) (upA p)) 391847)

/-! ### The kernel checks the tables -/

theorem stepA_ok : stepA = true := by decide +kernel
theorem stepB_ok : stepB = true := by decide +kernel
theorem finA_ok : finA = true := by decide +kernel
theorem finB_ok : finB = true := by decide +kernel
theorem startA_ok : startA = true := by decide +kernel
theorem startB_ok : startB = true := by decide +kernel

/-! ### The Perron roots and eigenvectors -/

/-- The Perron eigenvector of the matrix of `α`, as a polynomial in the eigenvalue. -/
noncomputable def vA (x : ℝ) : Fin 9 → ℝ :=
  ![(18 * x ^ 4 + 2 * x ^ 2 + 4 * x + 4) / 16,
    (18 * x ^ 4 + 2 * x ^ 2 + 4 * x + 4) / 16,
    (13 * x ^ 4 + 2 * x ^ 3 + 5 * x + 4) / 16,
    (8 * x ^ 4 - x ^ 3 + 2 * x ^ 2 + 2 * x + 1) / 16,
    (13 * x ^ 4 + 2 * x ^ 3 + 5 * x + 4) / 16,
    (10 * x ^ 4 - 2 * x ^ 3 + 4 * x + 2) / 16,
    (5 * x ^ 4 + x ^ 3 + x ^ 2 + 2 * x + 2) / 16,
    (8 * x ^ 4 - x ^ 3 + 2 * x ^ 2 + 2 * x + 1) / 16,
    (5 * x ^ 4 + x ^ 3 + x ^ 2 + 2 * x + 2) / 16]

lemma rootA : ∃ x : ℝ, 401923376 / 100000000 ≤ x ∧ x ≤ 401923377 / 100000000 ∧ x ^ 5 - 4 * x ^ 4 - x - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 5 - 4 * x ^ 4 - x - 1) (Set.Icc (401923376 / 100000000) (401923377 / 100000000)) := by
    fun_prop
  have := intermediate_value_Icc (by norm_num) hc
  obtain ⟨x, hx, h⟩ := this (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨x, hx.1, hx.2, h⟩

lemma vA_eig {x : ℝ} (h : x ^ 5 - 4 * x ^ 4 - x - 1 = 0) (i : Fin 9) : act α (vA x) i = x * vA x i := by
  fin_cases i <;> simp [act, vA]
  · linear_combination (-9/8) * h
  · linear_combination (-9/8) * h
  · linear_combination (-13/16) * h
  · linear_combination (-1/2) * h
  · linear_combination (-13/16) * h
  · linear_combination (-5/8) * h
  · linear_combination (-5/16) * h
  · linear_combination (-1/2) * h
  · linear_combination (-5/16) * h

def loAv : V9 := ⟨296, 296, 221, 129, 221, 156, 87, 129, 87⟩

def hiAv : V9 := ⟨297, 297, 222, 130, 222, 157, 88, 130, 88⟩

def flAv : V9 := ⟨296853, 296853, 221651, 129005, 221651, 156113, 87244, 129005, 87244⟩

def fhAv : V9 := ⟨296854, 296854, 221652, 129007, 221652, 156114, 87245, 129007, 87245⟩

lemma vA_bounds {x : ℝ} (h1 : 401923376 / 100000000 ≤ x) (h2 : x ≤ 401923377 / 100000000) (i : Fin 9) :
    flAv.f i ≤ 1000 * vA x i ∧ 1000 * vA x i ≤ fhAv.f i := by
  have l2 : (161542400 / 10000000 : ℝ) ≤ x ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
  have u2 : x ^ 2 ≤ (161542401 / 10000000 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) h2 2) (by norm_num)
  have l3 : (649276668 / 10000000 : ℝ) ≤ x ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3)
  have u3 : x ^ 3 ≤ (649276674 / 10000000 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) h2 3) (by norm_num)
  have l4 : (2609594705 / 10000000 : ℝ) ≤ x ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 4)
  have u4 : x ^ 4 ≤ (2609594732 / 10000000 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) h2 4) (by norm_num)
  fin_cases i <;> simp [vA, V9.f, flAv, fhAv] <;> constructor <;> linarith

lemma loA_le {x : ℝ} (h1 : 401923376 / 100000000 ≤ x) (h2 : x ≤ 401923377 / 100000000) (i : Fin 9) :
    loAv.f i ≤ vA x i := by
  have := (vA_bounds h1 h2 i).1
  revert this
  fin_cases i <;> simp [V9.f, flAv, loAv] <;> intro h <;> linarith

lemma le_hiA {x : ℝ} (h1 : 401923376 / 100000000 ≤ x) (h2 : x ≤ 401923377 / 100000000) (i : Fin 9) :
    vA x i ≤ hiAv.f i := by
  have := (vA_bounds h1 h2 i).2
  revert this
  fin_cases i <;> simp [V9.f, fhAv, hiAv] <;> intro h <;> linarith

/-- The Perron eigenvector of the matrix of `β`, as a polynomial in the eigenvalue. -/
noncomputable def vB (x : ℝ) : Fin 9 → ℝ :=
  ![(2 * x ^ 6 + 3 * x ^ 5 - x ^ 4 - 2 * x ^ 3) / 8,
    (2 * x ^ 6 + 3 * x ^ 5 - x ^ 4 - 2 * x ^ 3) / 8,
    (x ^ 6 + 4 * x ^ 5 + 4 * x ^ 4 + 4 * x ^ 3) / 8,
    (x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 3 * x ^ 3 + 4 * x ^ 2 + 2 * x) / 8,
    (4 * x ^ 5 + 9 * x ^ 4 + 5 * x ^ 3 + 5 * x ^ 2 + 4 * x + 2) / 8,
    (3 * x ^ 5 + 7 * x ^ 4 + 3 * x ^ 3 + 2 * x ^ 2) / 8,
    (2 * x ^ 5 + 6 * x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + 4 * x + 2) / 8,
    (2 * x ^ 6 - 2 * x ^ 4 - 3 * x ^ 3) / 8,
    (x ^ 6 + x ^ 5 + 3 * x ^ 4 + 3 * x ^ 3) / 8]

lemma rootB : ∃ x : ℝ, 381062697 / 100000000 ≤ x ∧ x ≤ 381062698 / 100000000 ∧ x ^ 7 - x ^ 6 - 7 * x ^ 5 - 12 * x ^ 4 - 6 * x ^ 3 - 7 * x ^ 2 - 4 * x - 2 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 7 - x ^ 6 - 7 * x ^ 5 - 12 * x ^ 4 - 6 * x ^ 3 - 7 * x ^ 2 - 4 * x - 2) (Set.Icc (381062697 / 100000000) (381062698 / 100000000)) := by
    fun_prop
  have := intermediate_value_Icc (by norm_num) hc
  obtain ⟨x, hx, h⟩ := this (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨x, hx.1, hx.2, h⟩

lemma vB_eig {x : ℝ} (h : x ^ 7 - x ^ 6 - 7 * x ^ 5 - 12 * x ^ 4 - 6 * x ^ 3 - 7 * x ^ 2 - 4 * x - 2 = 0) (i : Fin 9) : act β (vB x) i = x * vB x i := by
  fin_cases i <;> simp [act, vB]
  · linear_combination (-1/4) * h
  · linear_combination (-1/4) * h
  · linear_combination (-1/8) * h
  · linear_combination (-1/8) * h
  · linear_combination (0) * h
  · linear_combination (0) * h
  · linear_combination (0) * h
  · linear_combination (-1/4) * h
  · linear_combination (-1/8) * h

def loBv : V9 := ⟨1026, 1026, 917, 665, 684, 510, 415, 691, 582⟩

def hiBv : V9 := ⟨1027, 1027, 918, 666, 685, 511, 416, 692, 583⟩

def flBv : V9 := ⟨1026572, 1026572, 917567, 665276, 684773, 510189, 415376, 691988, 582984⟩

def fhBv : V9 := ⟨1026573, 1026573, 917569, 665278, 684774, 510190, 415377, 691990, 582985⟩

lemma vB_bounds {x : ℝ} (h1 : 381062697 / 100000000 ≤ x) (h2 : x ≤ 381062698 / 100000000) (i : Fin 9) :
    flBv.f i ≤ 1000 * vB x i ∧ 1000 * vB x i ≤ fhBv.f i := by
  have l2 : (145208779 / 10000000 : ℝ) ≤ x ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
  have u2 : x ^ 2 ≤ (145208780 / 10000000 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) h2 2) (by norm_num)
  have l3 : (553336489 / 10000000 : ℝ) ≤ x ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3)
  have u3 : x ^ 3 ≤ (553336495 / 10000000 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) h2 3) (by norm_num)
  have l4 : (2108558951 / 10000000 : ℝ) ≤ x ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 4)
  have u4 : x ^ 4 ≤ (2108558974 / 10000000 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) h2 4) (by norm_num)
  have l5 : (8034931607 / 10000000 : ℝ) ≤ x ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 5)
  have u5 : x ^ 5 ≤ (8034931713 / 10000000 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) h2 5) (by norm_num)
  have l6 : (30618127084 / 10000000 : ℝ) ≤ x ^ 6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 6)
  have u6 : x ^ 6 ≤ (30618127567 / 10000000 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) h2 6) (by norm_num)
  fin_cases i <;> simp [vB, V9.f, flBv, fhBv] <;> constructor <;> linarith

lemma loB_le {x : ℝ} (h1 : 381062697 / 100000000 ≤ x) (h2 : x ≤ 381062698 / 100000000) (i : Fin 9) :
    loBv.f i ≤ vB x i := by
  have := (vB_bounds h1 h2 i).1
  revert this
  fin_cases i <;> simp [V9.f, flBv, loBv] <;> intro h <;> linarith

lemma le_hiB {x : ℝ} (h1 : 381062697 / 100000000 ≤ x) (h2 : x ≤ 381062698 / 100000000) (i : Fin 9) :
    vB x i ≤ hiBv.f i := by
  have := (vB_bounds h1 h2 i).2
  revert this
  fin_cases i <;> simp [V9.f, fhBv, hiBv] <;> intro h <;> linarith

/-- Exchange of the two sides of the row, on the states. -/
def sw : Fin 9 → Fin 9 := ![0, 1, 4, 7, 2, 5, 8, 3, 6]

/-- The Perron eigenvector of the matrix of `γ`: that of `β` with the two sides of the row exchanged. -/
noncomputable def vC (x : ℝ) : Fin 9 → ℝ := fun i => vB x (sw i)

lemma act_sw (y : Fin 9 → ℝ) (i : Fin 9) : act γ (fun k => y (sw k)) i = act β y (sw i) := by
  fin_cases i <;> simp [act, sw] <;> ring

lemma vC_eig {x : ℝ} (h : x ^ 7 - x ^ 6 - 7 * x ^ 5 - 12 * x ^ 4 - 6 * x ^ 3 - 7 * x ^ 2 - 4 * x - 2 = 0) (i : Fin 9) : act γ (vC x) i = x * vC x i := by
  have := act_sw (vB x) i
  rw [vB_eig h] at this
  exact this

def loCv : V9 := ⟨1026, 1026, 684, 691, 917, 510, 582, 665, 415⟩

def hiCv : V9 := ⟨1027, 1027, 685, 692, 918, 511, 583, 666, 416⟩

lemma loC_le {x : ℝ} (h1 : 381062697 / 100000000 ≤ x) (h2 : x ≤ 381062698 / 100000000) (i : Fin 9) :
    loCv.f i ≤ vC x i := by
  have e : loCv.f i = loBv.f (sw i) := by fin_cases i <;> simp [V9.f, loCv, loBv, sw]
  rw [e]
  exact loB_le h1 h2 (sw i)

lemma le_hiC {x : ℝ} (h1 : 381062697 / 100000000 ≤ x) (h2 : x ≤ 381062698 / 100000000) (i : Fin 9) :
    vC x i ≤ hiCv.f i := by
  have e : hiCv.f i = hiBv.f (sw i) := by fin_cases i <;> simp [V9.f, hiCv, hiBv, sw]
  rw [e]
  exact le_hiB h1 h2 (sw i)

/-! ### The lower bound -/

lemma isB_iff {p : List HexType} : isB p = true ↔ p = [β, β, β, β, β] := by
  unfold isB; split <;> simp_all

lemma isC_iff {p : List HexType} : isC p = true ↔ p = [γ, γ, γ, γ, γ] := by
  unfold isC; split <;> simp_all

lemma isA_iff {p : List HexType} : isA p = true ↔ p = [α, α, α] := by
  unfold isA; split <;> simp_all

lemma mem_abc (l : HexType) : l ∈ abc := by cases l <;> simp [abc]

/-- The lower potential, on the first five letters of a word. -/
noncomputable def UB (x : ℝ) (p : List HexType) : Fin 9 → ℝ :=
  if isB p then vB x else if isC p then vC x else (tB.get p).f

/-- The upper potential, on the first three letters of a word. -/
noncomputable def UA (x : ℝ) (p : List HexType) : Fin 9 → ℝ :=
  if isA p then vA x else (tA.get p).f

section lower

variable {x : ℝ} (h1 : 381062697 / 100000000 ≤ x) (h2 : x ≤ 381062698 / 100000000)

include h1 h2

lemma loB_UB (p : List HexType) (i : Fin 9) : (loB p).f i ≤ UB x p i := by
  unfold UB
  split_ifs with h h'
  · rw [isB_iff.1 h]
    have : loB [β, β, β, β, β] = loBv := rfl
    rw [this]; exact loB_le h1 h2 i
  · rw [isC_iff.1 h']
    have : loB [γ, γ, γ, γ, γ] = loCv := rfl
    rw [this]; exact loC_le h1 h2 i
  · exact le_rfl

lemma UB_upB (p : List HexType) (i : Fin 9) : UB x p i ≤ (upB p).f i := by
  unfold UB
  split_ifs with h h'
  · rw [isB_iff.1 h]
    have : upB [β, β, β, β, β] = hiBv := rfl
    rw [this]; exact le_hiB h1 h2 i
  · rw [isC_iff.1 h']
    have : upB [γ, γ, γ, γ, γ] = hiCv := rfl
    rw [this]; exact le_hiC h1 h2 i
  · have : upB p = tB.get p := by simp [upB, h, h']
    rw [this]

lemma UB_nonneg (p : List HexType) (i : Fin 9) : 0 ≤ UB x p i :=
  le_trans (V9.f_nonneg _ _) (loB_UB h1 h2 p i)

lemma UB_step (hx : x ^ 7 - x ^ 6 - 7 * x ^ 5 - 12 * x ^ 4 - 6 * x ^ 3 - 7 * x ^ 2 - 4 * x - 2 = 0) {p : List HexType} (hp : p.length = 5) (l : HexType) (i : Fin 9) :
    x * UB x ((l :: p).take 5) i ≤ act l (UB x p) i := by
  have H := stepB_ok
  simp only [stepB, List.all_eq_true] at H
  have H := H p (mem_words' hp) l (mem_abc l)
  simp only [Bool.or_eq_true, Bool.and_eq_true] at H
  rcases H with (⟨hb, hl⟩ | ⟨hb, hl⟩) | H
  · have hl : l = β := by cases l <;> simp [isLetter] at hl ⊢
    rw [isB_iff.1 hb, hl]
    have e : UB x [β, β, β, β, β] = vB x := by simp [UB, isB]
    simp only [List.take_succ_cons, List.take_zero, e]
    exact (vB_eig hx i).ge
  · have hl : l = γ := by cases l <;> simp [isLetter] at hl ⊢
    rw [isC_iff.1 hb, hl]
    have e : UB x [γ, γ, γ, γ, γ] = vC x := by simp [UB, isB, isC]
    simp only [List.take_succ_cons, List.take_zero, e]
    exact (vC_eig hx i).ge
  · have H := V9.le_f H i
    rw [V9.smul_f, V9.smul_f, V9.act_f] at H
    have a := UB_upB h1 h2 ((l :: p).take 5) i
    have b := act_mono (loB_UB h1 h2 p) l i
    have c := UB_nonneg h1 h2 ((l :: p).take 5) i
    have d : x * UB x ((l :: p).take 5) i ≤ 381062698 / 100000000 * UB x ((l :: p).take 5) i :=
      mul_le_mul_of_nonneg_right h2 c
    push_cast at H
    linarith

lemma UB_grow (hx : x ^ 7 - x ^ 6 - 7 * x ^ 5 - 12 * x ^ 4 - 6 * x ^ 3 - 7 * x ^ 2 - 4 * x - 2 = 0) {z : List HexType} (hz : 5 ≤ z.length) {e : Fin 9 → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, c * UB x (z.take 5) i ≤ walk z e i) (w : List HexType) :
    ∀ i, c * x ^ w.length * UB x ((w ++ z).take 5) i ≤ walk (w ++ z) e i := by
  have x0 : 0 ≤ x := by linarith
  induction w with
  | nil => simpa using h
  | cons l w ih =>
    intro i
    have a := act_mono ih l i
    rw [act_smul] at a
    have hl : ((w ++ z).take 5).length = 5 := by simp; omega
    have b := UB_step h1 h2 hx hl l i
    have e1 : (l :: (w ++ z).take 5).take 5 = (l :: w ++ z).take 5 := by
      simp [List.take_succ_cons, List.take_take]
    rw [e1] at b
    have b := mul_le_mul_of_nonneg_left b (mul_nonneg hc (pow_nonneg x0 w.length))
    calc _ = c * x ^ w.length * (x * UB x ((l :: w ++ z).take 5) i) := by
            simp only [List.length_cons, pow_succ]; ring
      _ ≤ _ := b
      _ ≤ _ := a

lemma tr_lower (hx : x ^ 7 - x ^ 6 - 7 * x ^ 5 - 12 * x ^ 4 - 6 * x ^ 3 - 7 * x ^ 2 - 4 * x - 2 = 0) (w p t : List HexType) (hp : p.length = 3) (ht : t.length = 4)
    (hg : endB t = true) : (11705118 : ℝ) * x ^ w.length ≤ 1000 * tr (w ++ (p ++ t)) := by
  have x0 : 0 ≤ x := by linarith
  have hz : 5 ≤ (p ++ t).length := by simp; omega
  have hs : ∀ j i, ((cB.get t).f j / 1000) * UB x ((p ++ t).take 5) i ≤ walk (p ++ t) (e9 ℝ j) i := by
    intro j i
    have H := startB_ok
    simp only [startB, List.all_eq_true] at H
    have H := H t (mem_words' ht)
    simp only [hg, Bool.not_true, Bool.false_or, List.all_eq_true] at H
    have H := V9.le_f (H p (mem_words' hp) j (mem_nine j)) i
    rw [V9.smul_f, V9.smul_f, V9.walk_f, V9.walk_f, V9.e_f, ← V9.f_apply, ← walk_append] at H
    have a := mul_le_mul_of_nonneg_left (UB_upB h1 h2 ((p ++ t).take 5) i) (V9.f_nonneg (cB.get t) j)
    push_cast at H
    linarith
  have hq : ((w ++ (p ++ t)).take 5).length = 5 := by simp; omega
  have hf : 11705118 ≤ V9.dot (cB.get t) (loB ((w ++ (p ++ t)).take 5)) := by
    have H := finB_ok
    simp only [finB, List.all_eq_true] at H
    have H := H t (mem_words' ht)
    simp only [hg, Bool.not_true, Bool.false_or, List.all_eq_true] at H
    exact Nat.le_of_ble_eq_true (H _ (mem_words' hq))
  have hf : (11705118 : ℝ) ≤ ∑ j, (cB.get t).f j * (loB ((w ++ (p ++ t)).take 5)).f j := by
    rw [← V9.dot_f]; exact_mod_cast hf
  have hsum : ∑ j, ((cB.get t).f j / 1000) * x ^ w.length * (loB ((w ++ (p ++ t)).take 5)).f j ≤
      ∑ j, walk (w ++ (p ++ t)) (e9 ℝ j) j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have c0 : 0 ≤ (cB.get t).f j / 1000 := div_nonneg (V9.f_nonneg _ _) (by norm_num)
    refine le_trans ?_ (UB_grow h1 h2 hx hz c0 (hs j) w j)
    exact mul_le_mul_of_nonneg_left (loB_UB h1 h2 _ j) (mul_nonneg c0 (pow_nonneg x0 _))
  rw [← tr_cast] at hsum
  have e : ∑ j, ((cB.get t).f j / 1000) * x ^ w.length * (loB ((w ++ (p ++ t)).take 5)).f j =
      x ^ w.length / 1000 * ∑ j, (cB.get t).f j * (loB ((w ++ (p ++ t)).take 5)).f j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e] at hsum
  have := mul_le_mul_of_nonneg_left hf (div_nonneg (pow_nonneg x0 w.length) (by norm_num : (0 : ℝ) ≤ 1000))
  linarith

end lower

/-! ### The upper bound -/

section upper

variable {x : ℝ} (h1 : 401923376 / 100000000 ≤ x) (h2 : x ≤ 401923377 / 100000000)

include h1 h2

lemma loA_UA (p : List HexType) (i : Fin 9) : (loA p).f i ≤ UA x p i := by
  unfold UA
  split_ifs with h
  · rw [isA_iff.1 h]
    have : loA [α, α, α] = loAv := rfl
    rw [this]; exact loA_le h1 h2 i
  · have : loA p = tA.get p := by simp [loA, h]
    rw [this]

lemma UA_upA (p : List HexType) (i : Fin 9) : UA x p i ≤ (upA p).f i := by
  unfold UA
  split_ifs with h
  · rw [isA_iff.1 h]
    have : upA [α, α, α] = hiAv := rfl
    rw [this]; exact le_hiA h1 h2 i
  · exact le_rfl

lemma UA_nonneg (p : List HexType) (i : Fin 9) : 0 ≤ UA x p i :=
  le_trans (V9.f_nonneg _ _) (loA_UA h1 h2 p i)

lemma UA_step (hx : x ^ 5 - 4 * x ^ 4 - x - 1 = 0) {p : List HexType} (hp : p.length = 3) (l : HexType) (i : Fin 9) :
    act l (UA x p) i ≤ x * UA x ((l :: p).take 3) i := by
  have H := stepA_ok
  simp only [stepA, List.all_eq_true] at H
  have H := H p (mem_words' hp) l (mem_abc l)
  simp only [Bool.or_eq_true, Bool.and_eq_true] at H
  rcases H with ⟨hb, hl⟩ | H
  · have hl : l = α := by cases l <;> simp [isLetter] at hl ⊢
    rw [isA_iff.1 hb, hl]
    have e : UA x [α, α, α] = vA x := by simp [UA, isA]
    simp only [List.take_succ_cons, List.take_zero, e]
    exact (vA_eig hx i).le
  · have H := V9.le_f H i
    rw [V9.smul_f, V9.smul_f, V9.act_f] at H
    have a := loA_UA h1 h2 ((l :: p).take 3) i
    have b := act_mono (UA_upA h1 h2 p) l i
    have c := UA_nonneg h1 h2 ((l :: p).take 3) i
    have d : 401923376 / 100000000 * UA x ((l :: p).take 3) i ≤ x * UA x ((l :: p).take 3) i :=
      mul_le_mul_of_nonneg_right h1 c
    push_cast at H
    linarith

lemma UA_grow (hx : x ^ 5 - 4 * x ^ 4 - x - 1 = 0) {z : List HexType} (hz : 3 ≤ z.length) {e : Fin 9 → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, walk z e i ≤ c * UA x (z.take 3) i) (w : List HexType) :
    ∀ i, walk (w ++ z) e i ≤ c * x ^ w.length * UA x ((w ++ z).take 3) i := by
  have x0 : 0 ≤ x := by linarith
  induction w with
  | nil => simpa using h
  | cons l w ih =>
    intro i
    have a := act_mono ih l i
    rw [act_smul] at a
    have hl : ((w ++ z).take 3).length = 3 := by simp; omega
    have b := UA_step h1 h2 hx hl l i
    have e1 : (l :: (w ++ z).take 3).take 3 = (l :: w ++ z).take 3 := by
      simp [List.take_succ_cons, List.take_take]
    rw [e1] at b
    have b := mul_le_mul_of_nonneg_left b (mul_nonneg hc (pow_nonneg x0 w.length))
    calc _ ≤ _ := a
      _ ≤ _ := b
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

lemma tr_upper (hx : x ^ 5 - 4 * x ^ 4 - x - 1 = 0) (w p t : List HexType) (hp : p.length = 4) (ht : t.length = 2)
    (hg : endA t = true) : 100 * (tr (w ++ (p ++ t)) : ℝ) ≤ (391847 : ℝ) * x ^ w.length := by
  have x0 : 0 ≤ x := by linarith
  have hz : 3 ≤ (p ++ t).length := by simp; omega
  have hs : ∀ j i, walk (p ++ t) (e9 ℝ j) i ≤ ((cA.get t).f j / 100) * UA x ((p ++ t).take 3) i := by
    intro j i
    have H := startA_ok
    simp only [startA, List.all_eq_true] at H
    have H := H t (mem_words' ht)
    simp only [hg, Bool.not_true, Bool.false_or, List.all_eq_true] at H
    have H := V9.le_f (H p (mem_words' hp) j (mem_nine j)) i
    rw [V9.smul_f, V9.smul_f, V9.walk_f, V9.walk_f, V9.e_f, ← V9.f_apply, ← walk_append] at H
    have a := mul_le_mul_of_nonneg_left (loA_UA h1 h2 ((p ++ t).take 3) i) (V9.f_nonneg (cA.get t) j)
    push_cast at H
    linarith
  have hq : ((w ++ (p ++ t)).take 3).length = 3 := by simp; omega
  have hf : V9.dot (cA.get t) (upA ((w ++ (p ++ t)).take 3)) ≤ 391847 := by
    have H := finA_ok
    simp only [finA, List.all_eq_true] at H
    have H := H t (mem_words' ht)
    simp only [hg, Bool.not_true, Bool.false_or, List.all_eq_true] at H
    exact Nat.le_of_ble_eq_true (H _ (mem_words' hq))
  have hf : ∑ j, (cA.get t).f j * (upA ((w ++ (p ++ t)).take 3)).f j ≤ (391847 : ℝ) := by
    rw [← V9.dot_f]; exact_mod_cast hf
  have hsum : ∑ j, walk (w ++ (p ++ t)) (e9 ℝ j) j ≤
      ∑ j, ((cA.get t).f j / 100) * x ^ w.length * (upA ((w ++ (p ++ t)).take 3)).f j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have c0 : 0 ≤ (cA.get t).f j / 100 := div_nonneg (V9.f_nonneg _ _) (by norm_num)
    refine le_trans (UA_grow h1 h2 hx hz c0 (hs j) w j) ?_
    exact mul_le_mul_of_nonneg_left (UA_upA h1 h2 _ j) (mul_nonneg c0 (pow_nonneg x0 _))
  rw [← tr_cast] at hsum
  have e : ∑ j, ((cA.get t).f j / 100) * x ^ w.length * (upA ((w ++ (p ++ t)).take 3)).f j =
      x ^ w.length / 100 * ∑ j, (cA.get t).f j * (upA ((w ++ (p ++ t)).take 3)).f j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e] at hsum
  have := mul_le_mul_of_nonneg_left hf (div_nonneg (pow_nonneg x0 w.length) (by norm_num : (0 : ℝ) ≤ 100))
  linarith

end upper

/-! ### The words with one letter -/

lemma pure_le {x : ℝ} {l : HexType} {v : Fin 9 → ℝ} (hv : ∀ i, act l v i = x * v i)
    {z : List HexType} {e : Fin 9 → ℝ} {c : ℝ} (h : ∀ i, walk z e i ≤ c * v i) (n : ℕ) :
    ∀ i, walk (List.replicate n l ++ z) e i ≤ c * x ^ n * v i := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro i
    have a := act_mono ih l i
    rw [act_smul, hv] at a
    refine le_trans a (le_of_eq ?_)
    rw [pow_succ]; ring

lemma pure_ge {x : ℝ} {l : HexType} {v : Fin 9 → ℝ} (hv : ∀ i, act l v i = x * v i)
    {z : List HexType} {e : Fin 9 → ℝ} {c : ℝ} (h : ∀ i, c * v i ≤ walk z e i) (n : ℕ) :
    ∀ i, c * x ^ n * v i ≤ walk (List.replicate n l ++ z) e i := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro i
    have a := act_mono ih l i
    rw [act_smul, hv] at a
    refine le_trans (le_of_eq ?_) a
    rw [pow_succ]; ring

def pB : V9 := ⟨3689, 1836, 2464, 1494, 3298, 3689, 2391, 2098, 2490⟩

def pA : V9 := ⟨386, 202, 286, 111, 286, 386, 166, 111, 166⟩

theorem pB_ok : (nine.all fun j => V9.le (V9.smul 100000 (V9.walk (List.replicate 9 β) (V9.e j)))
    (V9.smul (pB.get j) flBv)) = true := by decide +kernel

theorem pA_ok : (nine.all fun j => V9.le (V9.smul (pA.get j) fhAv)
    (V9.smul 100000 (V9.walk (List.replicate 6 α) (V9.e j)))) = true := by decide +kernel

lemma tr_beta {x : ℝ} (h1 : 381062697 / 100000000 ≤ x) (h2 : x ≤ 381062698 / 100000000) (hx : x ^ 7 - x ^ 6 - 7 * x ^ 5 - 12 * x ^ 4 - 6 * x ^ 3 - 7 * x ^ 2 - 4 * x - 2 = 0) (n : ℕ) :
    100000 * (tr (List.replicate n β ++ List.replicate 9 β) : ℝ) ≤ 16963700812 * x ^ n := by
  have x0 : 0 ≤ x := by linarith
  have hs : ∀ j i, walk (List.replicate 9 β) (e9 ℝ j) i ≤ (pB.f j / 100) * vB x i := by
    intro j i
    have H := pB_ok
    simp only [List.all_eq_true] at H
    have H := V9.le_f (H j (mem_nine j)) i
    rw [V9.smul_f, V9.smul_f, V9.walk_f, V9.e_f, ← V9.f_apply] at H
    have a := mul_le_mul_of_nonneg_left (vB_bounds h1 h2 i).1 (V9.f_nonneg pB j)
    simp only [Nat.cast_ofNat] at H
    linarith
  have hsum : ∑ j, walk (List.replicate n β ++ List.replicate 9 β) (e9 ℝ j) j ≤
      ∑ j, (pB.f j / 100) * x ^ n * (fhBv.f j / 1000) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have c0 : 0 ≤ pB.f j / 100 := div_nonneg (V9.f_nonneg _ _) (by norm_num)
    refine le_trans (pure_le (vB_eig hx) (hs j) n j) ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg c0 (pow_nonneg x0 _))
    linarith [(vB_bounds h1 h2 j).2]
  rw [← tr_cast] at hsum
  have e : ∑ j, (pB.f j / 100) * x ^ n * (fhBv.f j / 1000) = x ^ n / 100000 * ∑ j, pB.f j * fhBv.f j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have d : V9.dot pB fhBv = 16963700812 := by decide +kernel
  rw [e, ← V9.dot_f, d] at hsum
  simp only [Nat.cast_ofNat] at hsum
  linarith

lemma tr_alpha {x : ℝ} (h1 : 401923376 / 100000000 ≤ x) (h2 : x ≤ 401923377 / 100000000) (hx : x ^ 5 - 4 * x ^ 4 - x - 1 = 0) (n : ℕ) :
    419197672 * x ^ n ≤ 100000 * (tr (List.replicate n α ++ List.replicate 6 α) : ℝ) := by
  have x0 : 0 ≤ x := by linarith
  have hs : ∀ j i, (pA.f j / 100) * vA x i ≤ walk (List.replicate 6 α) (e9 ℝ j) i := by
    intro j i
    have H := pA_ok
    simp only [List.all_eq_true] at H
    have H := V9.le_f (H j (mem_nine j)) i
    rw [V9.smul_f, V9.smul_f, V9.walk_f, V9.e_f, ← V9.f_apply] at H
    have a := mul_le_mul_of_nonneg_left (vA_bounds h1 h2 i).2 (V9.f_nonneg pA j)
    simp only [Nat.cast_ofNat] at H
    linarith
  have hsum : ∑ j, (pA.f j / 100) * x ^ n * (flAv.f j / 1000) ≤
      ∑ j, walk (List.replicate n α ++ List.replicate 6 α) (e9 ℝ j) j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have c0 : 0 ≤ pA.f j / 100 := div_nonneg (V9.f_nonneg _ _) (by norm_num)
    refine le_trans ?_ (pure_ge (vA_eig hx) (hs j) n j)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg c0 (pow_nonneg x0 _))
    linarith [(vA_bounds h1 h2 j).1]
  rw [← tr_cast] at hsum
  have e : ∑ j, (pA.f j / 100) * x ^ n * (flAv.f j / 1000) = x ^ n / 100000 * ∑ j, pA.f j * flAv.f j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have d : V9.dot pA flAv = 419197672 := by decide +kernel
  rw [e, ← V9.dot_f, d] at hsum
  simp only [Nat.cast_ofNat] at hsum
  linarith

/-- The trace, computed with the kernel's numbers. -/
def trV (w : List HexType) : ℕ := V9.dot ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩
  ⟨(V9.walk w (V9.e 0)).a0, (V9.walk w (V9.e 1)).a1, (V9.walk w (V9.e 2)).a2, (V9.walk w (V9.e 3)).a3,
    (V9.walk w (V9.e 4)).a4, (V9.walk w (V9.e 5)).a5, (V9.walk w (V9.e 6)).a6, (V9.walk w (V9.e 7)).a7,
    (V9.walk w (V9.e 8)).a8⟩

lemma trV_eq (w : List HexType) : tr w = trV w := by
  have h : (tr w : ℝ) = trV w := by
    rw [tr_cast, trV, V9.dot_f]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← V9.e_f, ← V9.walk_f]
    fin_cases j <;> simp [V9.f]
  exact_mod_cast h

theorem six_ok : ((words 6).all fun w => Nat.ble (trV (List.replicate 6 β)) (trV w)) = true := by decide +kernel

theorem seven_ok : trV (List.replicate 7 β) ≤ 11700 ∧ trV (List.replicate 8 β) ≤ 44550 := by decide +kernel

/-! ### Both inequalities for the traces -/

/-- Among the words of length at least 6 that end with `α` or with `βγ`, none has a smaller trace than `ββ⋯β`. -/
theorem trace_lower (w : List HexType) (hw : 6 ≤ w.length)
    (hg : ∃ w' t, w = w' ++ t ∧ (t = [α] ∨ t = [β, γ])) : tr (List.replicate w.length β) ≤ tr w := by
  rcases Nat.lt_or_ge w.length 7 with h7 | h7
  · have h6 : w.length = 6 := by omega
    have H := six_ok
    simp only [List.all_eq_true] at H
    have H := Nat.le_of_ble_eq_true (H w (mem_words' h6))
    rw [h6, trV_eq, trV_eq]; exact H
  · obtain ⟨u, p, t, rfl, hp, ht⟩ : ∃ u p t : List HexType, w = u ++ (p ++ t) ∧ p.length = 3 ∧ t.length = 4 := by
      refine ⟨w.take (w.length - 7), (w.drop (w.length - 7)).take 3, (w.drop (w.length - 7)).drop 3, ?_, ?_, ?_⟩
      · rw [List.take_append_drop, List.take_append_drop]
      · simp; omega
      · simp; omega
    have he : endB t = true := by
      obtain ⟨w', t', h, h'⟩ := hg
      rw [← List.append_assoc] at h
      match t, ht with
      | [a, b, c, d], _ =>
        rcases h' with rfl | rfl
        · have := congrArg List.reverse h
          simp at this
          rw [this.1]; rfl
        · have := congrArg List.reverse h
          simp at this
          rw [this.1, this.2.1]; rfl
    obtain ⟨x, h1, h2, hx⟩ := rootB
    have x0 : 0 ≤ x := by linarith
    have L := tr_lower h1 h2 hx u p t hp ht he
    have hlen : (u ++ (p ++ t)).length = u.length + 7 := by simp; omega
    rw [hlen]
    rcases Nat.lt_or_ge u.length 2 with h | h
    · obtain ⟨s1, s2⟩ := seven_ok
      have goal : (tr (List.replicate (u.length + 7) β) : ℝ) ≤ tr (u ++ (p ++ t)) := by
        rw [trV_eq (List.replicate _ _)]
        rcases (by omega : u.length = 0 ∨ u.length = 1) with h0 | h0 <;> rw [h0] at L ⊢
        · have : (trV (List.replicate 7 β) : ℝ) ≤ 11700 := by exact_mod_cast s1
          norm_num at L
          change (trV (List.replicate 7 β) : ℝ) ≤ _
          linarith
        · have : (trV (List.replicate 8 β) : ℝ) ≤ 44550 := by exact_mod_cast s2
          norm_num at L
          change (trV (List.replicate 8 β) : ℝ) ≤ _
          linarith
      exact_mod_cast goal
    · obtain ⟨n, hn⟩ : ∃ n, u.length = n + 2 := ⟨u.length - 2, by omega⟩
      have U := tr_beta h1 h2 hx n
      rw [← List.replicate_add] at U
      rw [hn] at L ⊢
      have goal : (tr (List.replicate (n + 2 + 7) β) : ℝ) ≤ tr (u ++ (p ++ t)) := by
        have x2 : (14.5 : ℝ) ≤ x ^ 2 := by nlinarith
        have xn := pow_nonneg x0 n
        have : (14.5 : ℝ) * x ^ n ≤ x ^ (n + 2) := by
          rw [pow_add, mul_comm]; exact mul_le_mul_of_nonneg_left x2 xn
        have e : n + 2 + 7 = n + 9 := by omega
        rw [e]
        linarith
      exact_mod_cast goal

/-- Among the words of length at least 6 that end with `β` or `γ`, none has a larger trace than `αα⋯α`. -/
theorem trace_upper (w : List HexType) (hw : 6 ≤ w.length)
    (hg : ∃ w' l, w = w' ++ [l] ∧ l ≠ α) : tr w ≤ tr (List.replicate w.length α) := by
  obtain ⟨u, p, t, rfl, hp, ht⟩ : ∃ u p t : List HexType, w = u ++ (p ++ t) ∧ p.length = 4 ∧ t.length = 2 := by
    refine ⟨w.take (w.length - 6), (w.drop (w.length - 6)).take 4, (w.drop (w.length - 6)).drop 4, ?_, ?_, ?_⟩
    · rw [List.take_append_drop, List.take_append_drop]
    · simp; omega
    · simp; omega
  have he : endA t = true := by
    obtain ⟨w', l, h, h'⟩ := hg
    rw [← List.append_assoc] at h
    match t, ht with
    | [a, b], _ =>
      have := congrArg List.reverse h
      simp at this
      rw [this.1]
      cases l with
      | α => exact absurd rfl h'
      | β => rfl
      | γ => rfl
  obtain ⟨x, h1, h2, hx⟩ := rootA
  have x0 : 0 ≤ x := by linarith
  have L := tr_upper h1 h2 hx u p t hp ht he
  have hlen : (u ++ (p ++ t)).length = u.length + 6 := by simp; omega
  rw [hlen]
  have U := tr_alpha h1 h2 hx u.length
  rw [← List.replicate_add] at U
  have xn := pow_nonneg x0 u.length
  have goal : (tr (u ++ (p ++ t)) : ℝ) ≤ tr (List.replicate (u.length + 6) α) := by linarith
  exact_mod_cast goal

/-! ### Closed walks -/

/-- The five marks of a state of a rung `u i v i` in a maximal matching. -/
structure Marks where
  /-- the rung itself is in the matching -/
  r : Bool
  /-- `u i` is matched along the hexagon `C i` -/
  ul : Bool
  /-- `u i` is matched along the hexagon `C (i+1)` -/
  ur : Bool
  /-- `v i` is matched along the hexagon `C i` -/
  vl : Bool
  /-- `v i` is matched along the hexagon `C (i+1)` -/
  vr : Bool

/-- The nine states of a rung. The ends of a rung are not both unmatched. -/
def stE : Fin 9 → Marks :=
  ![⟨true, false, false, false, false⟩, ⟨false, true, false, true, false⟩, ⟨false, true, false, false, true⟩,
    ⟨false, true, false, false, false⟩, ⟨false, false, true, true, false⟩, ⟨false, false, true, false, true⟩,
    ⟨false, false, true, false, false⟩, ⟨false, false, false, true, false⟩, ⟨false, false, false, false, true⟩]

/-- `u i` is matched. -/
def cu (s : Fin 9) : Bool := (stE s).r || (stE s).ul || (stE s).ur

/-- `v i` is matched. -/
def cv (s : Fin 9) : Bool := (stE s).r || (stE s).vl || (stE s).vr

/-- A path of length 1, 2, 3 between two rungs can be filled in: `f`, `g` say that the first, the last edge is in the
matching, and `a`, `b` that the first, the last vertex is matched. -/
def ok1 (f a g b : Bool) : Bool := (f == g) && (f || a || b)
def ok2 (f a g b : Bool) : Bool := !(f && g) && (f || g || (a && b))
def ok3 (f a g b : Bool) : Bool := (f == g) || (bif f then b else a)

/-- The transfer matrices. -/
def T (l : HexType) (s t : Fin 9) : Bool :=
  match l with
  | α => ok2 (stE s).ur (cu s) (stE t).ul (cu t) && ok2 (stE s).vr (cv s) (stE t).vl (cv t)
  | β => ok1 (stE s).ur (cu s) (stE t).ul (cu t) && ok3 (stE s).vr (cv s) (stE t).vl (cv t)
  | γ => ok3 (stE s).ur (cu s) (stE t).ul (cu t) && ok1 (stE s).vr (cv s) (stE t).vl (cv t)

lemma act_eq (l : HexType) (x : Fin 9 → ℕ) (i : Fin 9) :
    act l x i = ∑ j, (if T l i j = true then 1 else 0) * x j := by
  cases l <;> fin_cases i <;>
    simp [act, T, ok1, ok2, ok3, cu, cv, stE, Fin.sum_univ_succ] <;> ring

lemma sum_paths (b : Fin 9) : ∀ (n : ℕ) (w : Fin n → HexType) (a : Fin 9),
    ∑ c : Fin n → Fin 9, (∏ i : Fin n, if T (w i) ((Fin.cons a c : Fin (n + 1) → Fin 9) i.castSucc) (c i) = true then 1 else 0) *
      (if (Fin.cons a c : Fin (n + 1) → Fin 9) (Fin.last n) = b then 1 else 0) = walk (List.ofFn w) (e9 ℕ b) a := by
  intro n
  induction n with
  | zero => intro w a; simp [walk, e9]
  | succ n ih =>
    intro w a
    have hw : walk (List.ofFn w) (e9 ℕ b) a = act (w 0) (walk (List.ofFn fun i : Fin n => w i.succ) (e9 ℕ b)) a := by
      rw [List.ofFn_succ]; rfl
    rw [hw, act_eq, ← (Fin.consEquiv fun _ => Fin 9).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv, ← Fin.succ_last]

lemma cons_last_pred {n : ℕ} (c : Fin (n + 1) → Fin 9) (i : Fin (n + 1)) :
    (Fin.cons (c (Fin.last n)) c : Fin (n + 2) → Fin 9) i.castSucc = c (i - 1) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · have : (0 : Fin (n + 1)) - 1 = Fin.last n := by
      rw [sub_eq_iff_eq_add]; simp
    rw [this]; simp
  · have : k.succ - 1 = k.castSucc := by
      rw [sub_eq_iff_eq_add]; exact (Fin.coeSucc_eq_succ).symm
    rw [this, ← Fin.succ_castSucc, Fin.cons_succ]

lemma card_closed' {n : ℕ} (w : Fin (n + 1) → HexType) :
    Nat.card {c : Fin (n + 1) → Fin 9 // ∀ i : Fin (n + 1), T (w i) (c (i - 1)) (c i) = true} = tr (List.ofFn w) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, tr]
  simp_rw [← sum_paths]
  rw [Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∀ b : Fin 9, (Fin.cons b c : Fin (n + 2) → Fin 9) (Fin.last (n + 1)) = c (Fin.last n) := by
    intro b; rw [← Fin.succ_last, Fin.cons_succ]
  simp_rw [e]
  rw [Finset.sum_eq_single (c (Fin.last n))]
  · simp only [if_true, mul_one]
    simp_rw [cons_last_pred]
    rw [Finset.prod_ite_zero]
    simp
  · intro b _ hb; simp [hb.symm]
  · simp

/-- The word of the hexagons `C 0, …, C (h-1)`. -/
def toList {n : ℕ} (w : ZMod (n + 1) → HexType) : List HexType := List.ofFn (n := n + 1) w

/-- The closed walks along the cyclic word `w` are counted by the trace. -/
theorem card_closed {n : ℕ} (w : ZMod (n + 1) → HexType) :
    Nat.card {c : ZMod (n + 1) → Fin 9 // ∀ i, T (w i) (c (i - 1)) (c i) = true} = tr (toList w) :=
  card_closed' (n := n) w

/-! ### Maximal matchings as partner functions -/

section general

variable {V : Type} {G : SimpleGraph V}

/-- `p` sends each matched vertex to its partner, and at least one end of every edge is matched. -/
def Good (G : SimpleGraph V) (p : V → Option V) : Prop :=
  (∀ a b, p a = some b → G.Adj a b ∧ p b = some a) ∧ ∀ a b, G.Adj a b → p a ≠ none ∨ p b ≠ none

/-- The matching of a partner function. -/
def toSub {p : V → Option V} (hp : Good G p) : G.Subgraph where
  verts := {a | p a ≠ none}
  Adj a b := p a = some b
  adj_sub h := (hp.1 _ _ h).1
  edge_vert h := by simp [h]
  symm := ⟨fun a b h => (hp.1 a b h).2⟩

lemma toSub_maximal {p : V → Option V} (hp : Good G p) :
    Maximal (fun M : G.Subgraph => M.IsMatching) (toSub hp) := by
  constructor
  · intro a ha
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ha
    refine ⟨b, hb, fun c hc => ?_⟩
    have hc : p a = some c := hc
    rw [hb] at hc
    exact (Option.some.inj hc).symm
  · intro M hM hle
    have key : ∀ a b, M.Adj a b → p a = some b := by
      intro a b hab
      rcases hp.2 a b (M.adj_sub hab) with h | h
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h
        have : M.Adj a c := hle.2 hc
        rw [hc, (hM (M.edge_vert hab)).unique this hab]
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h
        have h1 : M.Adj b c := hle.2 hc
        have : c = a := (hM (M.edge_vert hab.symm)).unique h1 hab.symm
        rw [this] at hc
        exact (hp.1 _ _ hc).2
    refine ⟨fun a ha => ?_, fun a b hab => key a b hab⟩
    obtain ⟨b, hb, _⟩ := hM ha
    change p a ≠ none
    simp [key a b hb]

theorem zeta_eq (G : SimpleGraph V) : zeta G = Nat.card {p : V → Option V // Good G p} := by
  classical
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p : {p : V → Option V // Good G p} =>
      (⟨toSub p.2, toSub_maximal p.2⟩ : {M : G.Subgraph // Maximal (fun M' : G.Subgraph => M'.IsMatching) M}))
    ⟨?_, ?_⟩)).symm
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h : toSub hp = toSub hq := congrArg Subtype.val h
    have h' : ∀ a b, p a = some b ↔ q a = some b := fun a b => by
      have := congrArg (fun M : G.Subgraph => M.Adj a b) h
      exact iff_of_eq this
    refine Subtype.ext (funext fun a => ?_)
    exact Option.ext fun b => h' a b
  · rintro ⟨M, hM, hmax⟩
    let p : V → Option V := fun a => if h : ∃ b, M.Adj a b then some h.choose else none
    have hp : ∀ a b, p a = some b ↔ M.Adj a b := by
      intro a b
      by_cases h : ∃ b, M.Adj a b
      · have e : p a = some h.choose := by simp only [p, dif_pos h]
        rw [e]
        constructor
        · intro hb; rw [← Option.some.inj hb]; exact h.choose_spec
        · intro hb; rw [(hM (M.edge_vert hb)).unique h.choose_spec hb]
      · have e : p a = none := by simp only [p, dif_neg h]
        rw [e]
        exact ⟨fun hb => by simp at hb, fun hb => absurd ⟨b, hb⟩ h⟩
    have hn : ∀ a, p a = none → a ∉ M.support := by
      intro a ha hs
      obtain ⟨b, hb⟩ := (SimpleGraph.Subgraph.mem_support M).1 hs
      rw [(hp a b).2 hb] at ha; simp at ha
    have good : Good G p := by
      refine ⟨fun a b h => ⟨M.adj_sub ((hp a b).1 h), (hp b a).2 ((hp a b).1 h).symm⟩, fun a b hab => ?_⟩
      by_contra hcon
      push Not at hcon
      have hd : Disjoint M.support (G.subgraphOfAdj hab).support := by
        rw [SimpleGraph.support_subgraphOfAdj, Set.disjoint_right]
        rintro c (rfl | rfl)
        · exact hn _ hcon.1
        · exact hn _ hcon.2
      have hm : (M ⊔ G.subgraphOfAdj hab).IsMatching :=
        SimpleGraph.Subgraph.IsMatching.sup hM (SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hab) hd
      have h2 := (hmax hm le_sup_left).2 (show (M ⊔ G.subgraphOfAdj hab).Adj a b by simp)
      rw [(hp a b).2 h2] at hcon
      simp at hcon
    refine ⟨⟨p, good⟩, Subtype.ext ?_⟩
    refine SimpleGraph.Subgraph.ext ?_ ?_
    · ext a
      constructor
      · intro ha
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (show p a ≠ none from ha)
        exact M.edge_vert ((hp a b).1 hb)
      · intro ha
        obtain ⟨b, hb, _⟩ := hM ha
        change p a ≠ none
        simp [(hp a b).2 hb]
    · funext a b
      exact propext (hp a b)

/-! The partners of the inner vertices of a path of length 2 or 3. `f`, `g` say that the first, the last edge is in the
matching. -/

def mid2 (f g : Bool) (a b : V) : Option V := bif f then some a else bif g then some b else none
def fst3 (f g : Bool) (a n : V) : Option V := bif f then some a else bif g then none else some n
def lst3 (f g : Bool) (m b : V) : Option V := bif g then some b else bif f then none else some m

variable {p : V → Option V} (hp : Good G p) {f ca g cb : Bool}

include hp

lemma path1 {a b : V} (hab : G.Adj a b) (hf : f = true ↔ p a = some b) (hg : g = true ↔ p b = some a)
    (ha : ca = true ↔ p a ≠ none) (hb : cb = true ↔ p b ≠ none) : ok1 f ca g cb = true := by
  have h1 := hp.2 a b hab
  have h2 : p a = some b ↔ p b = some a := ⟨fun h => (hp.1 _ _ h).2, fun h => (hp.1 _ _ h).2⟩
  rw [← ha, ← hb] at h1
  rw [← hf, ← hg] at h2
  revert h1 h2
  cases f <;> cases g <;> cases ca <;> cases cb <;> simp [ok1]

lemma path2 {a m b : V} (hab : a ≠ b) (h1 : G.Adj a m) (h2 : G.Adj m b) (hm : ∀ c, G.Adj m c → c = a ∨ c = b)
    (hf : f = true ↔ p a = some m) (hg : g = true ↔ p b = some m)
    (ha : ca = true ↔ p a ≠ none) (hb : cb = true ↔ p b ≠ none) :
    ok2 f ca g cb = true ∧ p m = mid2 f g a b := by
  have e1 := hp.2 a m h1
  have e2 := hp.2 m b h2
  have s1 : p a = some m ↔ p m = some a := ⟨fun h => (hp.1 _ _ h).2, fun h => (hp.1 _ _ h).2⟩
  have s2 : p b = some m ↔ p m = some b := ⟨fun h => (hp.1 _ _ h).2, fun h => (hp.1 _ _ h).2⟩
  rw [← ha] at e1; rw [← hb] at e2; rw [← hf] at s1; rw [← hg] at s2
  rcases hq : p m with _ | c
  · rw [hq] at e1 e2 s1 s2
    revert e1 e2 s1 s2
    cases f <;> cases g <;> cases ca <;> cases cb <;> simp [ok2, mid2]
  · rcases hm c (hp.1 _ _ hq).1 with rfl | rfl
    · rw [hq] at e1 e2 s1 s2
      revert s1 s2
      cases f <;> cases g <;> simp [ok2, mid2, hab]
    · rw [hq] at e1 e2 s1 s2
      revert s1 s2
      cases f <;> cases g <;> simp [ok2, mid2, hab.symm]

lemma path3 {a m n b : V} (han : a ≠ n) (hmb : m ≠ b) (h1 : G.Adj a m) (h2 : G.Adj m n) (h3 : G.Adj n b)
    (hm : ∀ c, G.Adj m c → c = a ∨ c = n) (hn : ∀ c, G.Adj n c → c = m ∨ c = b)
    (hf : f = true ↔ p a = some m) (hg : g = true ↔ p b = some n)
    (ha : ca = true ↔ p a ≠ none) (hb : cb = true ↔ p b ≠ none) :
    ok3 f ca g cb = true ∧ p m = fst3 f g a n ∧ p n = lst3 f g m b := by
  have e1 := hp.2 a m h1
  have e2 := hp.2 m n h2
  have e3 := hp.2 n b h3
  have s1 : p a = some m ↔ p m = some a := ⟨fun h => (hp.1 _ _ h).2, fun h => (hp.1 _ _ h).2⟩
  have s2 : p m = some n ↔ p n = some m := ⟨fun h => (hp.1 _ _ h).2, fun h => (hp.1 _ _ h).2⟩
  have s3 : p b = some n ↔ p n = some b := ⟨fun h => (hp.1 _ _ h).2, fun h => (hp.1 _ _ h).2⟩
  have c1 : f = true → ca = true := fun h => ha.2 (by rw [hf.1 h]; simp)
  have c2 : g = true → cb = true := fun h => hb.2 (by rw [hg.1 h]; simp)
  rw [← ha] at e1; rw [← hb] at e3; rw [← hf] at s1; rw [← hg] at s3
  have q1 : p m = none ∨ p m = some a ∨ p m = some n := by
    rcases hq : p m with _ | c
    · simp
    · rcases hm c (hp.1 _ _ hq).1 with rfl | rfl <;> simp
  have q2 : p n = none ∨ p n = some m ∨ p n = some b := by
    rcases hq : p n with _ | c
    · simp
    · rcases hn c (hp.1 _ _ hq).1 with rfl | rfl <;> simp
  rcases q1 with q1 | q1 | q1 <;> rcases q2 with q2 | q2 | q2 <;>
    revert e1 e2 e3 s1 s2 s3 c1 c2 <;> rw [q1, q2] <;>
    cases f <;> cases g <;> cases ca <;> cases cb <;> simp [ok3, fst3, lst3, han, hmb, han.symm, hmb.symm]

end general

/-! ### The hexacyclic system -/

section system

open Vertex

variable {h : ℕ} (w : ZMod h → HexType)

/-- The neighbour of `u i` on the hexagon `C i`. -/
def nuL (i : ZMod h) : Vertex h := match w i with
  | α => x i
  | β => u (i - 1)
  | γ => y i

/-- The neighbour of `u i` on the hexagon `C (i+1)`. -/
def nuR (i : ZMod h) : Vertex h := match w (i + 1) with
  | α => x (i + 1)
  | β => u (i + 1)
  | γ => x (i + 1)

/-- The neighbour of `v i` on the hexagon `C i`. -/
def nvL (i : ZMod h) : Vertex h := match w i with
  | α => y i
  | β => y i
  | γ => v (i - 1)

/-- The neighbour of `v i` on the hexagon `C (i+1)`. -/
def nvR (i : ZMod h) : Vertex h := match w (i + 1) with
  | α => y (i + 1)
  | β => x (i + 1)
  | γ => v (i + 1)

/-- One edge of each pair of adjacent vertices, named by its hexagon. -/
inductive Edge : Vertex h → Vertex h → Prop
  | rung (i) : Edge (u i) (v i)
  | a1 (i) (hi : w i = α) : Edge (u (i - 1)) (x i)
  | a2 (i) (hi : w i = α) : Edge (x i) (u i)
  | a3 (i) (hi : w i = α) : Edge (v (i - 1)) (y i)
  | a4 (i) (hi : w i = α) : Edge (y i) (v i)
  | b1 (i) (hi : w i = β) : Edge (u (i - 1)) (u i)
  | b2 (i) (hi : w i = β) : Edge (v (i - 1)) (x i)
  | b3 (i) (hi : w i = β) : Edge (x i) (y i)
  | b4 (i) (hi : w i = β) : Edge (y i) (v i)
  | c1 (i) (hi : w i = γ) : Edge (v (i - 1)) (v i)
  | c2 (i) (hi : w i = γ) : Edge (u (i - 1)) (x i)
  | c3 (i) (hi : w i = γ) : Edge (x i) (y i)
  | c4 (i) (hi : w i = γ) : Edge (y i) (u i)

lemma infix_nil (a b c : Vertex h) : ¬ [a, b] <:+: [c] := by
  intro H; have := H.length_le; simp at this

lemma infix_two (a b c d : Vertex h) : [a, b] <:+: [c, d] ↔ a = c ∧ b = d := by
  rw [List.infix_cons_iff]; simp [infix_nil]

lemma infix_cons (a b c d : Vertex h) (l : List (Vertex h)) :
    [a, b] <:+: c :: d :: l ↔ (a = c ∧ b = d) ∨ [a, b] <:+: d :: l := by
  rw [List.infix_cons_iff]; simp

lemma edge_iff (a b : Vertex h) : Edge w a b ↔ ∃ i : ZMod h,
    (a = u i ∧ b = v i) ∨ [a, b] <:+: upperPath i (w i) ∨ [a, b] <:+: lowerPath i (w i) := by
  constructor
  · intro H
    cases H with
    | rung i => exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    | _ i hi => exact ⟨i, Or.inr (by simp [hi, upperPath, lowerPath, infix_cons, infix_nil])⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | H⟩
    · exact Edge.rung i
    · rcases hi : w i <;> simp only [hi, upperPath, lowerPath, infix_cons, infix_nil, or_false] at H
      · rcases H with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [Edge.a1 i hi, Edge.a2 i hi, Edge.a3 i hi, Edge.a4 i hi]
      · rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Edge.b1 i hi, Edge.b2 i hi, Edge.b3 i hi, Edge.b4 i hi]
      · rcases H with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        exacts [Edge.c2 i hi, Edge.c3 i hi, Edge.c4 i hi, Edge.c1 i hi]

variable [Fact (3 ≤ h)]

lemma one_ne : (1 : ZMod h) ≠ 0 := by
  have : Fact (1 < h) := ⟨lt_of_lt_of_le (by norm_num) (Fact.out : 3 ≤ h)⟩
  exact one_ne_zero

lemma two_ne : (1 : ZMod h) + 1 ≠ 0 := by
  have h3 : 3 ≤ h := Fact.out
  intro H
  have H : ((2 : ℕ) : ZMod h) = 0 := by push_cast; rw [← H]; ring
  rw [ZMod.natCast_eq_zero_iff] at H
  have := Nat.le_of_dvd (by norm_num) H
  omega

lemma pred_ne (i : ZMod h) : i - 1 ≠ i := by
  intro H; exact one_ne (h := h) (by linear_combination -H)

lemma succ_ne (i : ZMod h) : i + 1 ≠ i := by
  intro H; exact one_ne (h := h) (by linear_combination H)

lemma pred_ne_succ (i : ZMod h) : i - 1 ≠ i + 1 := by
  intro H; exact two_ne (h := h) (by linear_combination -H)

lemma adj_iff (a b : Vertex h) : (hexacyclicSystem w).Adj a b ↔ Edge w a b ∨ Edge w b a := by
  rw [hexacyclicSystem, SimpleGraph.fromRel_adj, ← edge_iff, ← edge_iff, and_iff_right_iff_imp]
  have key : ∀ a b, Edge w a b → a ≠ b := by
    intro a b H
    cases H <;> simp [one_ne]
  rintro (H | H)
  · exact key _ _ H
  · exact (key _ _ H).symm

lemma adj_u (i : ZMod h) (b : Vertex h) :
    (hexacyclicSystem w).Adj (u i) b ↔ b = v i ∨ b = nuL w i ∨ b = nuR w i := by
  rw [adj_iff]
  constructor
  · intro H
    generalize ha : u i = a at H
    rcases H with H | H <;> cases H <;> simp only [Vertex.u.injEq, reduceCtorEq] at ha <;> subst ha <;>
      simp_all [nuL, nuR]
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Edge.rung i)
    · unfold nuL
      rcases hi : w i <;> simp only
      · exact Or.inr (Edge.a2 i hi)
      · exact Or.inr (Edge.b1 i hi)
      · exact Or.inr (Edge.c4 i hi)
    · unfold nuR
      have e : u i = (u (i + 1 - 1) : Vertex h) := by simp
      rw [e]
      rcases hi : w (i + 1) <;> simp only
      · exact Or.inl (Edge.a1 _ hi)
      · exact Or.inl (Edge.b1 _ hi)
      · exact Or.inl (Edge.c2 _ hi)

lemma adj_v (i : ZMod h) (b : Vertex h) :
    (hexacyclicSystem w).Adj (v i) b ↔ b = u i ∨ b = nvL w i ∨ b = nvR w i := by
  rw [adj_iff]
  constructor
  · intro H
    generalize ha : v i = a at H
    rcases H with H | H <;> cases H <;> simp only [Vertex.v.injEq, reduceCtorEq] at ha <;> subst ha <;>
      simp_all [nvL, nvR]
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Edge.rung i)
    · unfold nvL
      rcases hi : w i <;> simp only
      · exact Or.inr (Edge.a4 i hi)
      · exact Or.inr (Edge.b4 i hi)
      · exact Or.inr (Edge.c1 i hi)
    · unfold nvR
      have e : v i = (v (i + 1 - 1) : Vertex h) := by simp
      rw [e]
      rcases hi : w (i + 1) <;> simp only
      · exact Or.inl (Edge.a3 _ hi)
      · exact Or.inl (Edge.b2 _ hi)
      · exact Or.inl (Edge.c1 _ hi)

lemma adj_x {i : ZMod h} {b : Vertex h} (H : (hexacyclicSystem w).Adj (x i) b) :
    (w i = α ∧ (b = u (i - 1) ∨ b = u i)) ∨ (w i = β ∧ (b = v (i - 1) ∨ b = y i)) ∨
      (w i = γ ∧ (b = u (i - 1) ∨ b = y i)) := by
  rw [adj_iff] at H
  generalize ha : x i = a at H
  rcases H with H | H <;> cases H <;> simp only [Vertex.x.injEq, reduceCtorEq] at ha <;> subst ha <;> simp_all

lemma adj_y {i : ZMod h} {b : Vertex h} (H : (hexacyclicSystem w).Adj (y i) b) :
    (w i = α ∧ (b = v (i - 1) ∨ b = v i)) ∨ (w i = β ∧ (b = x i ∨ b = v i)) ∨
      (w i = γ ∧ (b = x i ∨ b = u i)) := by
  rw [adj_iff] at H
  generalize ha : y i = a at H
  rcases H with H | H <;> cases H <;> simp only [Vertex.y.injEq, reduceCtorEq] at ha <;> subst ha <;> simp_all

/-! ### From closed walks to matchings -/

/-- The partner of the end `m` of a rung, whose other end is `o`. -/
def dE (r l r' : Bool) (o nl nr : Vertex h) : Option (Vertex h) :=
  bif r then some o else bif l then some nl else bif r' then some nr else none

/-- The partner function of a sequence of states. -/
def dec (c : ZMod h → Fin 9) : Vertex h → Option (Vertex h)
  | u i => dE (stE (c i)).r (stE (c i)).ul (stE (c i)).ur (v i) (nuL w i) (nuR w i)
  | v i => dE (stE (c i)).r (stE (c i)).vl (stE (c i)).vr (u i) (nvL w i) (nvR w i)
  | x i => match w i with
    | α => mid2 (stE (c (i - 1))).ur (stE (c i)).ul (u (i - 1)) (u i)
    | β => fst3 (stE (c (i - 1))).vr (stE (c i)).vl (v (i - 1)) (y i)
    | γ => fst3 (stE (c (i - 1))).ur (stE (c i)).ul (u (i - 1)) (y i)
  | y i => match w i with
    | α => mid2 (stE (c (i - 1))).vr (stE (c i)).vl (v (i - 1)) (v i)
    | β => lst3 (stE (c (i - 1))).vr (stE (c i)).vl (x i) (v i)
    | γ => lst3 (stE (c (i - 1))).ur (stE (c i)).ul (x i) (u i)

lemma excl (s : Fin 9) : ((stE s).r = true → (stE s).ul = false ∧ (stE s).ur = false ∧ (stE s).vl = false ∧ (stE s).vr = false) ∧
    ((stE s).ul = true → (stE s).ur = false) ∧ ((stE s).vl = true → (stE s).vr = false) ∧
    (cu s = true ∨ cv s = true) := by
  revert s; decide

lemma cu_of (s : Fin 9) : ((stE s).ul = true → cu s = true) ∧ ((stE s).ur = true → cu s = true) := by
  revert s; decide

lemma cv_of (s : Fin 9) : ((stE s).vl = true → cv s = true) ∧ ((stE s).vr = true → cv s = true) := by
  revert s; decide

omit [Fact (3 ≤ h)] in
lemma dec_u_ne (c : ZMod h → Fin 9) (i : ZMod h) : dec w c (u i) ≠ none ↔ cu (c i) = true := by
  simp only [dec, dE, cu]
  cases (stE (c i)).r <;> cases (stE (c i)).ul <;> cases (stE (c i)).ur <;> simp

omit [Fact (3 ≤ h)] in
lemma dec_v_ne (c : ZMod h → Fin 9) (i : ZMod h) : dec w c (v i) ≠ none ↔ cv (c i) = true := by
  simp only [dec, dE, cv]
  cases (stE (c i)).r <;> cases (stE (c i)).vl <;> cases (stE (c i)).vr <;> simp

section walk

omit [Fact (3 ≤ h)]

variable {w} {c : ZMod h → Fin 9} (hc : ∀ i, T (w i) (c (i - 1)) (c i) = true)

lemma dec_ul {i : ZMod h} (H : (stE (c i)).ul = true) : dec w c (u i) = some (nuL w i) := by
  have : (stE (c i)).r = false := by
    by_contra hr; simp only [Bool.not_eq_false] at hr; simp [((excl (c i)).1 hr).1] at H
  simp [dec, dE, this, H]

lemma dec_ur {i : ZMod h} (H : (stE (c i)).ur = true) : dec w c (u i) = some (nuR w i) := by
  have h1 : (stE (c i)).r = false := by
    by_contra hr; simp only [Bool.not_eq_false] at hr; simp [((excl (c i)).1 hr).2.1] at H
  have h2 : (stE (c i)).ul = false := by
    by_contra hr; simp only [Bool.not_eq_false] at hr; simp [(excl (c i)).2.1 hr] at H
  simp [dec, dE, h1, h2, H]

lemma dec_vl {i : ZMod h} (H : (stE (c i)).vl = true) : dec w c (v i) = some (nvL w i) := by
  have : (stE (c i)).r = false := by
    by_contra hr; simp only [Bool.not_eq_false] at hr; simp [((excl (c i)).1 hr).2.2.1] at H
  simp [dec, dE, this, H]

lemma dec_vr {i : ZMod h} (H : (stE (c i)).vr = true) : dec w c (v i) = some (nvR w i) := by
  have h1 : (stE (c i)).r = false := by
    by_contra hr; simp only [Bool.not_eq_false] at hr; simp [((excl (c i)).1 hr).2.2.2] at H
  have h2 : (stE (c i)).vl = false := by
    by_contra hr; simp only [Bool.not_eq_false] at hr; simp [(excl (c i)).2.2.1 hr] at H
  simp [dec, dE, h1, h2, H]

lemma nuR_pred (i : ZMod h) : nuR w (i - 1) = match w i with
    | α => x i
    | β => u i
    | γ => x i := by
  simp [nuR]

lemma nvR_pred (i : ZMod h) : nvR w (i - 1) = match w i with
    | α => y i
    | β => x i
    | γ => v i := by
  simp [nvR]

include hc

/-- The conditions of the transfer matrix at the hexagon `C i`. -/
lemma cond (i : ZMod h) :
    (w i = α → ok2 (stE (c (i - 1))).ur (cu (c (i - 1))) (stE (c i)).ul (cu (c i)) = true ∧
      ok2 (stE (c (i - 1))).vr (cv (c (i - 1))) (stE (c i)).vl (cv (c i)) = true) ∧
    (w i = β → ok1 (stE (c (i - 1))).ur (cu (c (i - 1))) (stE (c i)).ul (cu (c i)) = true ∧
      ok3 (stE (c (i - 1))).vr (cv (c (i - 1))) (stE (c i)).vl (cv (c i)) = true) ∧
    (w i = γ → ok3 (stE (c (i - 1))).ur (cu (c (i - 1))) (stE (c i)).ul (cu (c i)) = true ∧
      ok1 (stE (c (i - 1))).vr (cv (c (i - 1))) (stE (c i)).vl (cv (c i)) = true) := by
  have := hc i
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩ <;> rw [hi] at this <;>
    simpa [T] using this

lemma back_ul {i : ZMod h} (H : (stE (c i)).ul = true) : dec w c (nuL w i) = some (u i) := by
  obtain ⟨A, B, C⟩ := cond hc i
  rcases hi : w i
  · have := (A hi).1
    rw [H] at this
    have f : (stE (c (i - 1))).ur = false := by
      revert this; cases (stE (c (i - 1))).ur <;> simp [ok2]
    simp [nuL, hi, dec, mid2, H, f]
  · have := (B hi).1
    rw [H] at this
    have f : (stE (c (i - 1))).ur = true := by
      revert this; cases (stE (c (i - 1))).ur <;> simp [ok1]
    have e : nuL w i = u (i - 1) := by simp [nuL, hi]
    rw [e, dec_ur f, nuR_pred, hi]
  · simp [nuL, hi, dec, lst3, H]

lemma back_vl {i : ZMod h} (H : (stE (c i)).vl = true) : dec w c (nvL w i) = some (v i) := by
  obtain ⟨A, B, C⟩ := cond hc i
  rcases hi : w i
  · have := (A hi).2
    rw [H] at this
    have f : (stE (c (i - 1))).vr = false := by
      revert this; cases (stE (c (i - 1))).vr <;> simp [ok2]
    simp [nvL, hi, dec, mid2, H, f]
  · simp [nvL, hi, dec, lst3, H]
  · have := (C hi).2
    rw [H] at this
    have f : (stE (c (i - 1))).vr = true := by
      revert this; cases (stE (c (i - 1))).vr <;> simp [ok1]
    have e : nvL w i = v (i - 1) := by simp [nvL, hi]
    rw [e, dec_vr f, nvR_pred, hi]

lemma back_ur' {i : ZMod h} (H : (stE (c (i - 1))).ur = true) : dec w c (nuR w (i - 1)) = some (u (i - 1)) := by
  obtain ⟨A, B, C⟩ := cond hc i
  rw [nuR_pred]
  rcases hi : w i
  · simp [hi, dec, mid2, H]
  · have := (B hi).1
    rw [H] at this
    have f : (stE (c i)).ul = true := by
      revert this; cases (stE (c i)).ul <;> simp [ok1]
    simp only
    rw [dec_ul f]; simp [nuL, hi]
  · simp [hi, dec, fst3, H]

lemma back_vr' {i : ZMod h} (H : (stE (c (i - 1))).vr = true) : dec w c (nvR w (i - 1)) = some (v (i - 1)) := by
  obtain ⟨A, B, C⟩ := cond hc i
  rw [nvR_pred]
  rcases hi : w i
  · simp [hi, dec, mid2, H]
  · simp [hi, dec, fst3, H]
  · have := (C hi).2
    rw [H] at this
    have f : (stE (c i)).vl = true := by
      revert this; cases (stE (c i)).vl <;> simp [ok1]
    simp only
    rw [dec_vl f]; simp [nvL, hi]

lemma back_ur {i : ZMod h} (H : (stE (c i)).ur = true) : dec w c (nuR w i) = some (u i) := by
  have := back_ur' hc (i := i + 1) (by simpa using H)
  simpa using this

lemma back_vr {i : ZMod h} (H : (stE (c i)).vr = true) : dec w c (nvR w i) = some (v i) := by
  have := back_vr' hc (i := i + 1) (by simpa using H)
  simpa using this

end walk

section cover

omit [Fact (3 ≤ h)]

variable {f a g b : Bool} {p q : Vertex h}

lemma cov1 (ha : f = true → a = true) (H : ok1 f a g b = true) : a = true ∨ b = true := by
  revert ha H; cases f <;> cases a <;> cases g <;> cases b <;> simp [ok1]

lemma cov2a (H : ok2 f a g b = true) : a = true ∨ mid2 f g p q ≠ none := by
  revert H; cases f <;> cases a <;> cases g <;> cases b <;> simp [ok2, mid2]

lemma cov2b (H : ok2 f a g b = true) : mid2 f g p q ≠ none ∨ b = true := by
  revert H; cases f <;> cases a <;> cases g <;> cases b <;> simp [ok2, mid2]

lemma cov3a (H : ok3 f a g b = true) : a = true ∨ fst3 f g p q ≠ none := by
  revert H; cases f <;> cases a <;> cases g <;> cases b <;> simp [ok3, fst3]

lemma cov3m {r s : Vertex h} : fst3 f g p q ≠ none ∨ lst3 f g r s ≠ none := by
  cases f <;> cases g <;> simp [fst3, lst3]

lemma cov3b (H : ok3 f a g b = true) : lst3 f g p q ≠ none ∨ b = true := by
  revert H; cases f <;> cases a <;> cases g <;> cases b <;> simp [ok3, lst3]

end cover

lemma dec_good {c : ZMod h → Fin 9} (hc : ∀ i, T (w i) (c (i - 1)) (c i) = true) :
    Good (hexacyclicSystem w) (dec w c) := by
  constructor
  · intro a b H
    cases a with
    | u i =>
      rw [adj_u]
      by_cases hr : (stE (c i)).r = true
      · have : b = v i := by simpa [dec, dE, hr, eq_comm] using H
        subst this
        exact ⟨Or.inl rfl, by simp [dec, dE, hr]⟩
      by_cases hl : (stE (c i)).ul = true
      · rw [dec_ul hl] at H
        obtain rfl := Option.some.inj H
        exact ⟨Or.inr (Or.inl rfl), back_ul hc hl⟩
      by_cases hr' : (stE (c i)).ur = true
      · rw [dec_ur hr'] at H
        obtain rfl := Option.some.inj H
        exact ⟨Or.inr (Or.inr rfl), back_ur hc hr'⟩
      · simp only [Bool.not_eq_true] at hr hl hr'
        simp [dec, dE, hr, hl, hr'] at H
    | v i =>
      rw [adj_v]
      by_cases hr : (stE (c i)).r = true
      · have : b = u i := by simpa [dec, dE, hr, eq_comm] using H
        subst this
        exact ⟨Or.inl rfl, by simp [dec, dE, hr]⟩
      by_cases hl : (stE (c i)).vl = true
      · rw [dec_vl hl] at H
        obtain rfl := Option.some.inj H
        exact ⟨Or.inr (Or.inl rfl), back_vl hc hl⟩
      by_cases hr' : (stE (c i)).vr = true
      · rw [dec_vr hr'] at H
        obtain rfl := Option.some.inj H
        exact ⟨Or.inr (Or.inr rfl), back_vr hc hr'⟩
      · simp only [Bool.not_eq_true] at hr hl hr'
        simp [dec, dE, hr, hl, hr'] at H
    | x i =>
      rw [adj_iff]
      rcases hi : w i
      · rcases f : (stE (c (i - 1))).ur <;> rcases g : (stE (c i)).ul <;> simp [dec, hi, mid2, f, g] at H <;> subst H
        · exact ⟨Or.inl (Edge.a2 i hi), by rw [dec_ul g]; simp [nuL, hi]⟩
        · exact ⟨Or.inr (Edge.a1 i hi), by rw [dec_ur f, nuR_pred, hi]⟩
        · exact ⟨Or.inr (Edge.a1 i hi), by rw [dec_ur f, nuR_pred, hi]⟩
      · rcases f : (stE (c (i - 1))).vr <;> rcases g : (stE (c i)).vl <;> simp [dec, hi, fst3, f, g] at H <;> subst H
        · exact ⟨Or.inl (Edge.b3 i hi), by simp [dec, hi, lst3, f, g]⟩
        · exact ⟨Or.inr (Edge.b2 i hi), by rw [dec_vr f, nvR_pred, hi]⟩
        · exact ⟨Or.inr (Edge.b2 i hi), by rw [dec_vr f, nvR_pred, hi]⟩
      · rcases f : (stE (c (i - 1))).ur <;> rcases g : (stE (c i)).ul <;> simp [dec, hi, fst3, f, g] at H <;> subst H
        · exact ⟨Or.inl (Edge.c3 i hi), by simp [dec, hi, lst3, f, g]⟩
        · exact ⟨Or.inr (Edge.c2 i hi), by rw [dec_ur f, nuR_pred, hi]⟩
        · exact ⟨Or.inr (Edge.c2 i hi), by rw [dec_ur f, nuR_pred, hi]⟩
    | y i =>
      rw [adj_iff]
      rcases hi : w i
      · rcases f : (stE (c (i - 1))).vr <;> rcases g : (stE (c i)).vl <;> simp [dec, hi, mid2, f, g] at H <;> subst H
        · exact ⟨Or.inl (Edge.a4 i hi), by rw [dec_vl g]; simp [nvL, hi]⟩
        · exact ⟨Or.inr (Edge.a3 i hi), by rw [dec_vr f, nvR_pred, hi]⟩
        · exact ⟨Or.inr (Edge.a3 i hi), by rw [dec_vr f, nvR_pred, hi]⟩
      · rcases f : (stE (c (i - 1))).vr <;> rcases g : (stE (c i)).vl <;> simp [dec, hi, lst3, f, g] at H <;> subst H
        · exact ⟨Or.inr (Edge.b3 i hi), by simp [dec, hi, fst3, f, g]⟩
        · exact ⟨Or.inl (Edge.b4 i hi), by rw [dec_vl g]; simp [nvL, hi]⟩
        · exact ⟨Or.inl (Edge.b4 i hi), by rw [dec_vl g]; simp [nvL, hi]⟩
      · rcases f : (stE (c (i - 1))).ur <;> rcases g : (stE (c i)).ul <;> simp [dec, hi, lst3, f, g] at H <;> subst H
        · exact ⟨Or.inr (Edge.c3 i hi), by simp [dec, hi, fst3, f, g]⟩
        · exact ⟨Or.inl (Edge.c4 i hi), by rw [dec_ul g]; simp [nuL, hi]⟩
        · exact ⟨Or.inl (Edge.c4 i hi), by rw [dec_ul g]; simp [nuL, hi]⟩
  · have key : ∀ a b, Edge w a b → dec w c a ≠ none ∨ dec w c b ≠ none := by
      intro a b H
      cases H with
      | rung i => rw [dec_u_ne, dec_v_ne]; exact (excl (c i)).2.2.2
      | a1 i hi => rw [dec_u_ne]; simp only [dec, hi]; exact cov2a ((cond hc i).1 hi).1
      | a2 i hi => rw [dec_u_ne]; simp only [dec, hi]; exact cov2b ((cond hc i).1 hi).1
      | a3 i hi => rw [dec_v_ne]; simp only [dec, hi]; exact cov2a ((cond hc i).1 hi).2
      | a4 i hi => rw [dec_v_ne]; simp only [dec, hi]; exact cov2b ((cond hc i).1 hi).2
      | b1 i hi =>
        rw [dec_u_ne, dec_u_ne]
        exact cov1 (cu_of _).2 ((cond hc i).2.1 hi).1
      | b2 i hi => rw [dec_v_ne]; simp only [dec, hi]; exact cov3a ((cond hc i).2.1 hi).2
      | b3 i hi => simp only [dec, hi]; exact cov3m
      | b4 i hi => rw [dec_v_ne]; simp only [dec, hi]; exact cov3b ((cond hc i).2.1 hi).2
      | c1 i hi =>
        rw [dec_v_ne, dec_v_ne]
        exact cov1 (cv_of _).2 ((cond hc i).2.2 hi).2
      | c2 i hi => rw [dec_u_ne]; simp only [dec, hi]; exact cov3a ((cond hc i).2.2 hi).1
      | c3 i hi => simp only [dec, hi]; exact cov3m
      | c4 i hi => rw [dec_u_ne]; simp only [dec, hi]; exact cov3b ((cond hc i).2.2 hi).1
    intro a b H
    rcases (adj_iff w a b).1 H with H | H
    · exact key a b H
    · exact (key b a H).symm

end system

/-! ### From matchings to closed walks -/

section back

open Vertex

variable {h : ℕ} (w : ZMod h → HexType) [Fact (3 ≤ h)]

lemma nu_ne (i : ZMod h) : nuL w i ≠ v i ∧ nuR w i ≠ v i ∧ nuL w i ≠ nuR w i := by
  refine ⟨?_, ?_, ?_⟩
  · unfold nuL; rcases w i <;> simp
  · unfold nuR; rcases w (i + 1) <;> simp
  · unfold nuL nuR
    rcases w i <;> rcases w (i + 1) <;> simp [(succ_ne i).symm, pred_ne_succ]

lemma nv_ne (i : ZMod h) : nvL w i ≠ u i ∧ nvR w i ≠ u i ∧ nvL w i ≠ nvR w i := by
  refine ⟨?_, ?_, ?_⟩
  · unfold nvL; rcases w i <;> simp
  · unfold nvR; rcases w (i + 1) <;> simp
  · unfold nvL nvR
    rcases w i <;> rcases w (i + 1) <;> simp [(succ_ne i).symm, pred_ne_succ]

/-- The marks of the state can be read off the partners. -/
lemma marks_u (s : Fin 9) (i : ZMod h) {q : Option (Vertex h)}
    (hq : q = dE (stE s).r (stE s).ul (stE s).ur (v i) (nuL w i) (nuR w i)) :
    ((stE s).r = true ↔ q = some (v i)) ∧ ((stE s).ul = true ↔ q = some (nuL w i)) ∧
      ((stE s).ur = true ↔ q = some (nuR w i)) ∧ (cu s = true ↔ q ≠ none) := by
  obtain ⟨a, b, c⟩ := nu_ne w i
  subst hq
  fin_cases s <;> simp [stE, cu, dE, a, b, c, a.symm, b.symm, c.symm]

lemma marks_v (s : Fin 9) (i : ZMod h) {q : Option (Vertex h)}
    (hq : q = dE (stE s).r (stE s).vl (stE s).vr (u i) (nvL w i) (nvR w i)) :
    ((stE s).r = true ↔ q = some (u i)) ∧ ((stE s).vl = true ↔ q = some (nvL w i)) ∧
      ((stE s).vr = true ↔ q = some (nvR w i)) ∧ (cv s = true ↔ q ≠ none) := by
  obtain ⟨a, b, c⟩ := nv_ne w i
  subst hq
  fin_cases s <;> simp [stE, cv, dE, a, b, c, a.symm, b.symm, c.symm]

lemma marks_inj (s t : Fin 9) (h1 : (stE s).r = (stE t).r) (h2 : (stE s).ul = (stE t).ul)
    (h3 : (stE s).ur = (stE t).ur) (h4 : (stE s).vl = (stE t).vl) (h5 : (stE s).vr = (stE t).vr) : s = t := by
  revert s t; decide

lemma dec_inj {c c' : ZMod h → Fin 9} (H : dec w c = dec w c') : c = c' := by
  funext i
  obtain ⟨a1, a2, a3, -⟩ := marks_u w (c i) i (q := dec w c (u i)) rfl
  obtain ⟨b1, b2, b3, -⟩ := marks_u w (c' i) i (q := dec w c' (u i)) rfl
  obtain ⟨-, a5, a6, -⟩ := marks_v w (c i) i (q := dec w c (v i)) rfl
  obtain ⟨-, b5, b6, -⟩ := marks_v w (c' i) i (q := dec w c' (v i)) rfl
  rw [H] at a1 a2 a3 a5 a6
  exact marks_inj _ _ (Bool.eq_iff_iff.2 (a1.trans b1.symm)) (Bool.eq_iff_iff.2 (a2.trans b2.symm))
    (Bool.eq_iff_iff.2 (a3.trans b3.symm)) (Bool.eq_iff_iff.2 (a5.trans b5.symm)) (Bool.eq_iff_iff.2 (a6.trans b6.symm))

variable {w} {p : Vertex h → Option (Vertex h)} (hp : Good (hexacyclicSystem w) p)

include hp

lemma exists_state (i : ZMod h) : ∃ s : Fin 9,
    p (u i) = dE (stE s).r (stE s).ul (stE s).ur (v i) (nuL w i) (nuR w i) ∧
      p (v i) = dE (stE s).r (stE s).vl (stE s).vr (u i) (nvL w i) (nvR w i) := by
  obtain ⟨a, b, c⟩ := nu_ne w i
  obtain ⟨a', b', c'⟩ := nv_ne w i
  have e : p (u i) = some (v i) ↔ p (v i) = some (u i) := ⟨fun h => (hp.1 _ _ h).2, fun h => (hp.1 _ _ h).2⟩
  have n := hp.2 (u i) (v i) ((adj_u w i _).2 (Or.inl rfl))
  have hu : p (u i) = none ∨ p (u i) = some (v i) ∨ p (u i) = some (nuL w i) ∨ p (u i) = some (nuR w i) := by
    rcases hq : p (u i) with _ | b
    · simp
    · have := (adj_u w i b).1 (hp.1 _ _ hq).1
      simpa using this
  have hv : p (v i) = none ∨ p (v i) = some (u i) ∨ p (v i) = some (nvL w i) ∨ p (v i) = some (nvR w i) := by
    rcases hq : p (v i) with _ | b
    · simp
    · have := (adj_v w i b).1 (hp.1 _ _ hq).1
      simpa using this
  rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;> rw [hu, hv] at e n <;>
    simp [a, b, a', b'] at e n <;> rw [hu, hv]
  · exact ⟨7, rfl, rfl⟩
  · exact ⟨8, rfl, rfl⟩
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨3, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩
  · exact ⟨6, rfl, rfl⟩
  · exact ⟨4, rfl, rfl⟩
  · exact ⟨5, rfl, rfl⟩

lemma exists_walk : ∃ c : ZMod h → Fin 9, (∀ i, T (w i) (c (i - 1)) (c i) = true) ∧ dec w c = p := by
  choose c hu hv using exists_state hp
  have key : ∀ i, T (w i) (c (i - 1)) (c i) = true ∧ dec w c (x i) = p (x i) ∧ dec w c (y i) = p (y i) := by
    intro i
    obtain ⟨-, -, f, ca⟩ := marks_u w _ _ (hu (i - 1))
    obtain ⟨-, g, -, cb⟩ := marks_u w _ _ (hu i)
    obtain ⟨-, -, f', ca'⟩ := marks_v w _ _ (hv (i - 1))
    obtain ⟨-, g', -, cb'⟩ := marks_v w _ _ (hv i)
    rw [nuR_pred] at f
    rw [nvR_pred] at f'
    rcases hi : w i
    · simp only [hi, nuL, nvL] at f g f' g'
      obtain ⟨A1, A2⟩ := path2 hp (a := u (i - 1)) (m := x i) (b := u i) (by simp [one_ne])
        ((adj_iff w _ _).2 (Or.inl (Edge.a1 i hi))) ((adj_iff w _ _).2 (Or.inl (Edge.a2 i hi)))
        (fun d hd => by simpa [hi] using adj_x w hd) f g ca cb
      obtain ⟨B1, B2⟩ := path2 hp (a := v (i - 1)) (m := y i) (b := v i) (by simp [one_ne])
        ((adj_iff w _ _).2 (Or.inl (Edge.a3 i hi))) ((adj_iff w _ _).2 (Or.inl (Edge.a4 i hi)))
        (fun d hd => by simpa [hi] using adj_y w hd) f' g' ca' cb'
      exact ⟨by simp [T, A1, B1], by simp [dec, hi, A2], by simp [dec, hi, B2]⟩
    · simp only [hi, nuL, nvL] at f g f' g'
      have A1 := path1 hp (a := u (i - 1)) (b := u i) ((adj_iff w _ _).2 (Or.inl (Edge.b1 i hi))) f g ca cb
      obtain ⟨B1, B2, B3⟩ := path3 hp (a := v (i - 1)) (m := x i) (n := y i) (b := v i) (by simp) (by simp)
        ((adj_iff w _ _).2 (Or.inl (Edge.b2 i hi))) ((adj_iff w _ _).2 (Or.inl (Edge.b3 i hi)))
        ((adj_iff w _ _).2 (Or.inl (Edge.b4 i hi)))
        (fun d hd => by simpa [hi] using adj_x w hd) (fun d hd => by simpa [hi] using adj_y w hd) f' g' ca' cb'
      exact ⟨by simp [T, A1, B1], by simp [dec, hi, B2], by simp [dec, hi, B3]⟩
    · simp only [hi, nuL, nvL] at f g f' g'
      have A1 := path1 hp (a := v (i - 1)) (b := v i) ((adj_iff w _ _).2 (Or.inl (Edge.c1 i hi))) f' g' ca' cb'
      obtain ⟨B1, B2, B3⟩ := path3 hp (a := u (i - 1)) (m := x i) (n := y i) (b := u i) (by simp) (by simp)
        ((adj_iff w _ _).2 (Or.inl (Edge.c2 i hi))) ((adj_iff w _ _).2 (Or.inl (Edge.c3 i hi)))
        ((adj_iff w _ _).2 (Or.inl (Edge.c4 i hi)))
        (fun d hd => by simpa [hi] using adj_x w hd) (fun d hd => by simpa [hi] using adj_y w hd) f g ca cb
      exact ⟨by simp [T, A1, B1], by simp [dec, hi, B2], by simp [dec, hi, B3]⟩
  refine ⟨c, fun i => (key i).1, funext fun a => ?_⟩
  cases a with
  | u i => exact (hu i).symm
  | v i => exact (hv i).symm
  | x i => exact (key i).2.1
  | y i => exact (key i).2.2

omit hp

variable (w)

/-- The maximal matchings of the graph are counted by the closed walks. -/
theorem zeta_walks : zeta (hexacyclicSystem w) =
    Nat.card {c : ZMod h → Fin 9 // ∀ i, T (w i) (c (i - 1)) (c i) = true} := by
  rw [zeta_eq]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : {c : ZMod h → Fin 9 // ∀ i, T (w i) (c (i - 1)) (c i) = true} =>
      (⟨dec w c.1, dec_good w c.2⟩ : {p : Vertex h → Option (Vertex h) // Good (hexacyclicSystem w) p}))
    ⟨?_, ?_⟩)).symm
  · intro c c' H
    exact Subtype.ext (dec_inj w (congrArg Subtype.val H))
  · rintro ⟨p, hp⟩
    obtain ⟨c, hc, rfl⟩ := exists_walk hp
    exact ⟨⟨c, hc⟩, rfl⟩

end back

/-! ### Rotation of the word, and the end of the proof -/

/-- Turning the ring does not change the number of closed walks. -/
lemma card_rotate {h : ℕ} (w : ZMod h → HexType) (k : ZMod h) :
    Nat.card {c : ZMod h → Fin 9 // ∀ i, T (w (i + k)) (c (i - 1)) (c i) = true} =
      Nat.card {c : ZMod h → Fin 9 // ∀ i, T (w i) (c (i - 1)) (c i) = true} := by
  refine Nat.card_congr ((Equiv.arrowCongr (Equiv.addRight k) (Equiv.refl (Fin 9))).subtypeEquiv fun c => ?_)
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.addRight_symm,
    Equiv.coe_addRight]
  constructor
  · intro H i
    have := H (i + -k)
    rw [show i + -k + k = i by ring] at this
    rw [show i - 1 + -k = i + -k - 1 by ring]
    exact this
  · intro H i
    have := H (i + k)
    rw [show i + k + -k = i by ring, show i + k - 1 + -k = i - 1 by ring] at this
    exact this

lemma zeta_tr {n : ℕ} (hn : 5 ≤ n) (w : ZMod (n + 1) → HexType) (k : ZMod (n + 1)) :
    zeta (hexacyclicSystem w) = tr (toList fun i => w (i + k)) := by
  have : Fact (3 ≤ n + 1) := ⟨by omega⟩
  rw [zeta_walks, ← card_rotate w k, card_closed]

lemma toList_const {n : ℕ} (l : HexType) : toList (n := n) (fun _ => l) = List.replicate (n + 1) l := by
  simp only [toList]; exact List.ofFn_const (n + 1) l

lemma toList_length {n : ℕ} (w : ZMod (n + 1) → HexType) : (toList w).length = n + 1 :=
  List.length_ofFn (n := n + 1) (f := w)

lemma ofFn_last {n : ℕ} (w : Fin (n + 1) → HexType) : ∃ w', List.ofFn w = w' ++ [w (-1)] := by
  have e : (Fin.last n : Fin (n + 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]; simp
  exact ⟨_, by rw [List.ofFn_succ', List.concat_eq_append, e]⟩

lemma ofFn_last_two {n : ℕ} (w : Fin (n + 2) → HexType) : ∃ w', List.ofFn w = w' ++ [w (-1 - 1), w (-1)] := by
  have e : (Fin.last (n + 1) : Fin (n + 2)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]; simp
  have e' : (Fin.last n).castSucc = (-1 - 1 : Fin (n + 2)) := by
    rw [← e, eq_sub_iff_add_eq, Fin.coeSucc_eq_succ, Fin.succ_last]
  refine ⟨List.ofFn fun i : Fin n => w i.castSucc.castSucc, ?_⟩
  rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append, e, e', List.append_assoc]
  rfl

lemma toList_last {n : ℕ} (w : ZMod (n + 1) → HexType) : ∃ w', toList w = w' ++ [w (-1)] :=
  ofFn_last (n := n) w

lemma toList_last_two {n : ℕ} (w : ZMod (n + 2) → HexType) : ∃ w', toList w = w' ++ [w (-1 - 1), w (-1)] :=
  ofFn_last_two (n := n) w

/-- A cyclic word that is not constant `β` and not constant `γ` contains `α` or `βγ`. -/
lemma exists_cut {n : ℕ} (w : ZMod (n + 1) → HexType) (hβ : w ≠ fun _ => β) (hγ : w ≠ fun _ => γ) :
    (∃ k, w k = α) ∨ ∃ k, w (k - 1) = β ∧ w k = γ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have step : ∀ k, w k = β → w (k + 1) = β := by
    intro k hk
    have a := h1 (k + 1)
    have b := h2 (k + 1) (by simpa using hk)
    rcases hw : w (k + 1) <;> simp_all
  by_cases hb : ∃ k, w k = β
  · obtain ⟨k, hk⟩ := hb
    apply hβ
    funext i
    have : ∀ m : ℕ, w (k + m) = β := by
      intro m
      induction m with
      | zero => simpa using hk
      | succ m ih => have := step _ ih; push_cast; rwa [← add_assoc]
    have := this (i - k).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  · push Not at hb
    apply hγ
    funext i
    have a := h1 i
    have b := hb i
    rcases hw : w i <;> simp_all

/-- `β` and `γ` exchange the two sides of the ring. -/
lemma tr_gamma (n : ℕ) : tr (List.replicate n γ) = tr (List.replicate n β) := by
  have key : ∀ (n : ℕ) (e : Fin 9 → ℕ) (i : Fin 9),
      walk (List.replicate n γ) (fun k => e (sw k)) i = walk (List.replicate n β) e (sw i) := by
    intro n e
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      change act γ (walk (List.replicate n γ) fun k => e (sw k)) i = act β (walk (List.replicate n β) e) (sw i)
      rw [funext ih]
      generalize walk (List.replicate n β) e = z
      fin_cases i <;> simp [act, sw] <;> ring
  have sw_sw : ∀ i, sw (sw i) = i := by decide
  have he : ∀ j, e9 ℕ j = fun k => e9 ℕ (sw j) (sw k) := by decide
  unfold tr
  refine Finset.sum_bij (fun j _ => sw j) (by simp) (fun a _ b _ hab => ?_) (fun b _ => ⟨sw b, by simp, sw_sw b⟩) ?_
  · have := congrArg sw hab; rwa [sw_sw, sw_sw] at this
  · intro j _
    rw [he j, key]

theorem main_proof : ∀ h : ℕ, 6 ≤ h → ∀ w : ZMod h → HexType,
    zeta (hexacyclicSystem fun _ : ZMod h => β) ≤ zeta (hexacyclicSystem w) ∧
      zeta (hexacyclicSystem w) ≤ zeta (hexacyclicSystem fun _ : ZMod h => α) := by
  intro h hh w
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 + 1 := ⟨h - 2, by omega⟩
  have hn : 5 ≤ n + 1 := by omega
  have hc : ∀ l, zeta (hexacyclicSystem fun _ : ZMod (n + 1 + 1) => l) = tr (List.replicate (n + 1 + 1) l) := by
    intro l; rw [zeta_tr hn _ 0, toList_const]
  rw [hc, hc]
  constructor
  · by_cases hβ : w = fun _ => β
    · rw [hβ, hc]
    by_cases hγ : w = fun _ => γ
    · rw [hγ, hc, tr_gamma]
    have fin : ∀ k, (∃ w' t, toList (fun i => w (i + k)) = w' ++ t ∧ (t = [α] ∨ t = [β, γ])) →
        tr (List.replicate (n + 1 + 1) β) ≤ zeta (hexacyclicSystem w) := by
      intro k H
      have L := trace_lower (toList fun i => w (i + k)) (by rw [toList_length]; omega) H
      rwa [toList_length, ← zeta_tr hn w k] at L
    rcases exists_cut w hβ hγ with ⟨k, hk⟩ | ⟨k, hk1, hk2⟩
    · refine fin (k + 1) ?_
      obtain ⟨w', hw'⟩ := toList_last (fun i => w (i + (k + 1)))
      refine ⟨w', _, hw', Or.inl ?_⟩
      rw [show (-1 : ZMod (n + 1 + 1)) + (k + 1) = k by ring, hk]
    · refine fin (k + 1) ?_
      obtain ⟨w', hw'⟩ := toList_last_two (fun i => w (i + (k + 1)))
      refine ⟨w', _, hw', Or.inr ?_⟩
      rw [show (-1 : ZMod (n + 1 + 1)) + (k + 1) = k by ring,
        show (-1 - 1 : ZMod (n + 1 + 1)) + (k + 1) = k - 1 by ring, hk1, hk2]
  · by_cases hα : w = fun _ => α
    · rw [hα, hc]
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ α := by
      by_contra hcon; push Not at hcon; exact hα (funext hcon)
    obtain ⟨w', hw'⟩ := toList_last (fun i => w (i + (k + 1)))
    rw [show (-1 : ZMod (n + 1 + 1)) + (k + 1) = k by ring] at hw'
    have U := trace_upper (toList fun i => w (i + (k + 1))) (by rw [toList_length]; omega) ⟨w', _, hw', hk⟩
    rwa [toList_length, ← zeta_tr hn w (k + 1)] at U

end Hexa

theorem OMA.solution : type_of% @OMA.S_hexacyclic_systems_maximal_matchings.main := Hexa.main_proof
