import OMAStatements.S_oeis_a288351

/-!
A288351, counting form. Original Lean solution by @ceejcake (#60051). New proof by @LRC07.
This uses the bounded-product argument from our proof for the companion A288350.

Absolute differences and products at most eight suffice. Thus every intermediate
magnitude stays below ten. The positive digits are kept in order. This also
avoids fractions entirely.

We certify small sets of possible exceptions by word length. Starting with a
bad word, removing the first digit or contracting ANY adjacent pair must give
a bad word. Otherwise a formula can be lifted back to solve the original word.
At length seven there are at most 137 candidates and none extend to length eight.
The tables are untrusted upper bounds. Neither sortedness nor the generator is
needed for soundness. All seven transitions are checked by the kernel.
-/

namespace SmallDigits
open OMA.S_oeis_a288351

inductive Tree where
  | e
  | n (x : ℕ) (l r : Tree)
open SmallDigits.Tree

def has : Tree → ℕ → Bool
  | e, _ => false
  | n a l r, x => if Nat.beq x a then true else if Nat.ble x a then has l x else has r x

def every (p : ℕ → Bool) : Tree → Bool
  | e => true
  | n a l r => p a && every p l && every p r

-- The first digit is the units digit. Prefix r has place value b.
def inspect (T : Tree) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m+1, w, r, b =>
    let x := w % 10
    let v := w / 10
    let y := v % 10
    let f := fun z => has T (r + b * (z + 10 * (v / 10)))
    f (x-y + (y-x)) && (Nat.ble 9 (x*y) || f (x*y)) &&
      inspect T m v (r+b*x) (b*10)

def tests (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p (i+1) && tests p i

def transition (m : ℕ) (T U : Tree) : Bool :=
  every (fun t => tests (fun i =>
    !(inspect T m (i+10*t) 0 1) || has U (i+10*t)) 9) T

/-- Evaluation using only magnitude of a difference and products no larger than eight. -/
inductive Makes : List ℕ → ℕ → Prop where
  | digit (x : ℕ) (h : x ≤ 9) : Makes [x] x
  | diff {s t x y} : Makes s x → Makes t y → Makes (s++t) (x-y+(y-x))
  | mul {s t x y} : Makes s x → Makes t y → x*y ≤ 8 → Makes (s++t) (x*y)

theorem formula {s x} (h : Makes s x) :
    ∃ f : Formula, f.digits = s ∧ f.eval = some (x : ℚ) := by
  induction h with
  | digit x => exact ⟨.digit x,rfl,rfl⟩
  | @diff s t x y _ _ l r =>
    obtain ⟨a,ha,va⟩ := l
    obtain ⟨b,hb,vb⟩ := r
    rcases le_total y x with h | h
    · exact ⟨.sub a b, by simp [Formula.digits,ha,hb],
        by simp [Formula.eval,va,vb,Nat.sub_eq_zero_of_le h,Nat.cast_sub h]⟩
    · exact ⟨.neg (.sub a b), by simp [Formula.digits,ha,hb],
        by simp [Formula.eval,va,vb,Nat.sub_eq_zero_of_le h,Nat.cast_sub h]⟩
  | mul _ _ _ l r =>
    obtain ⟨a,ha,va⟩ := l
    obtain ⟨b,hb,vb⟩ := r
    exact ⟨.mul a b, by simp [Formula.digits,ha,hb], by simp [Formula.eval,va,vb]⟩

structure Piece where
  ds : List ℕ
  val : ℕ
  small : val ≤ 9
  built : Makes ds val

def digits (xs : List Piece) := xs.flatMap Piece.ds

def Bad (xs : List Piece) := ¬ Makes (digits xs) 0

theorem tailBad {x xs} (h : Bad (x :: xs)) : Bad xs := by
  intro t
  apply h
  simpa [digits] using Makes.mul x.built t (by simp)

def code : List Piece → ℕ
  | [] => 0
  | x :: xs => x.val + 10*code xs

theorem code_mod (x xs) : code (x :: xs) % 10 = x.val := by
  rw [code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := x.small; omega)]

theorem code_div (x xs) : code (x :: xs) / 10 = code xs := by
  rw [code,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (show x.val < 10 by have := x.small; omega),zero_add]

theorem code_append (l r) : code (l ++ r) = code l + 10^l.length * code r := by
  induction l with
  | nil => simp [code]
  | cons x l ih => simp only [List.cons_append,code,ih,List.length_cons,pow_succ]; ring

theorem has_all {T : Tree} {p : ℕ → Bool} {x : ℕ} (h : every p T = true)
    (hx : has T x = true) : p x = true := by
  induction T with
  | e => simp [has] at hx
  | n y l r hl hr =>
    simp only [every,Bool.and_eq_true] at h
    rw [has] at hx
    split at hx
    · rename_i he
      rw [Nat.beq_eq] at he
      exact he.symm ▸ h.1.1
    split at hx
    · exact hl h.1.2 hx
    · exact hr h.2 hx

theorem test_all {p : ℕ → Bool} {k i : ℕ} (h : tests p k = true) (hi : 0 < i)
    (le : i ≤ k) : p i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tests,Bool.and_eq_true] at h
    by_cases e : i = k+1
    · rw [e, h.1]
    exact ih h.2 (by omega)

def Covers (m : ℕ) (T : Tree) : Prop :=
  ∀ w : List Piece, w.length = m → Bad w → has T (code w) = true

theorem inspect_bad {T : Tree} {m : ℕ} (cov : Covers m T)
    (l w : List Piece) (len : l.length + w.length = m+1) (bad : Bad (l ++ w)) :
    inspect T (w.length-1) (code w) (code l) (10^l.length) = true := by
  induction w generalizing l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have con (z : ℕ) (hz : z ≤ 9) (hm : Makes (x.ds++y.ds) z) :
          has T (code l + 10^l.length*(z + 10*code ys)) = true := by
        let c : Piece := ⟨_,z,hz,hm⟩
        have h := cov (l ++ c :: ys) (by simp at len ⊢; omega) (by
          intro ht
          apply bad
          simpa [digits,c,List.append_assoc] using ht)
        rw [code_append,code] at h
        exact h
      have nxt := ih (l++[x]) (by simp at len ⊢; omega) (by simpa using bad)
      simp only [List.length_cons,Nat.add_sub_cancel,List.length_append,
        code_append,show code [x] = x.val by simp [code]] at nxt
      simp only [List.length_cons,Nat.add_sub_cancel,inspect,code_mod,code_div,Bool.and_eq_true,
        Bool.or_eq_true,Nat.ble_eq]
      refine ⟨⟨con _ (by have := x.small; have := y.small; omega)
        (.diff x.built y.built),?_⟩,nxt⟩
      rcases le_or_gt 9 (x.val*y.val) with h|h
      · exact Or.inl h
      exact Or.inr (con _ (by omega) (.mul x.built y.built (by omega)))

theorem absorb {s : List ℕ} (h : Makes s 0) (t : List Piece) :
    Makes (s ++ digits t) 0 := by
  induction t using List.reverseRecOn with
  | nil => simpa [digits] using h
  | append_singleton t x ih =>
    simpa [digits,List.append_assoc] using Makes.mul ih x.built (by simp)

theorem advance {m T U} (cov : Covers m T) (cert : transition m T U = true) :
    Covers (m+1) U := by
  rintro (_|⟨⟨s,d,sm,b⟩,xs⟩) len bad
  · simp at len
  have eq : xs.length = m := by simpa using len
  have pos : 0 < d := by
    by_contra! z
    have e : d = 0 := by omega
    subst d
    exact bad (absorb b xs)
  have chk := test_all (has_all (p := fun i => tests (fun a =>
      !(inspect T m (a+10*i) 0 1) || has U (a+10*i)) 9)
      cert (cov xs eq (tailBad bad))) pos sm
  have yes := inspect_bad cov [] ((⟨s,d,sm,b⟩ : Piece) :: xs) (by simpa using len)
    (show Bad ([] ++ (⟨s,d,sm,b⟩ : Piece) :: xs) from bad)
  change inspect T (xs.length+1-1) (d+10*code xs) 0 (10^0) = true at yes
  rw [Nat.add_sub_cancel,eq,pow_zero] at yes
  change has U (d+10*code xs) = true
  simpa only [yes,Bool.not_true,Bool.false_or] using chk

def B1 : Tree :=
  (n 5
   (n 3 (n 2 (n 1 e e) e) (n 4 e e))
   (n 8 (n 7 (n 6 e e) e) (n 9 e e)))

def B2 : Tree :=
  (n 56
   (n 34
    (n 23
     (n 16
      (n 14 (n 13 (n 12 e e) e) (n 15 e e))
      (n 19 (n 18 (n 17 e e) e) (n 21 e e)))
     (n 28 (n 26 (n 25 (n 24 e e) e) (n 27 e e)) (n 31 (n 29 e e) (n 32 e e))))
    (n 45
     (n 39 (n 37 (n 36 (n 35 e e) e) (n 38 e e)) (n 42 (n 41 e e) (n 43 e e)))
     (n 51 (n 48 (n 47 (n 46 e e) e) (n 49 e e)) (n 53 (n 52 e e) (n 54 e e)))))
   (n 78
    (n 67
     (n 62 (n 59 (n 58 (n 57 e e) e) (n 61 e e)) (n 64 (n 63 e e) (n 65 e e)))
     (n 73 (n 71 (n 69 (n 68 e e) e) (n 72 e e)) (n 75 (n 74 e e) (n 76 e e))))
    (n 89
     (n 84 (n 82 (n 81 (n 79 e e) e) (n 83 e e)) (n 86 (n 85 e e) (n 87 e e)))
     (n 95 (n 93 (n 92 (n 91 e e) e) (n 94 e e)) (n 97 (n 96 e e) (n 98 e e))))))

def B3l : Tree :=
  (n 354
   (n 237
    (n 168
     (n 146
      (n 135
       (n 127 (n 125 (n 124 e e) (n 126 e e)) (n 129 (n 128 e e) (n 131 e e)))
       (n 139 (n 137 (n 136 e e) (n 138 e e)) (n 142 (n 141 e e) e)))
      (n 157
       (n 151 (n 148 (n 147 e e) (n 149 e e)) (n 153 (n 152 e e) e))
       (n 162 (n 159 (n 158 e e) (n 161 e e)) (n 164 (n 163 e e) e))))
     (n 192
      (n 181
       (n 173 (n 171 (n 169 e e) (n 172 e e)) (n 175 (n 174 e e) (n 179 e e)))
       (n 185 (n 183 (n 182 e e) (n 184 e e)) (n 191 (n 186 e e) e)))
      (n 215
       (n 196 (n 194 (n 193 e e) (n 195 e e)) (n 214 (n 197 e e) e))
       (n 219 (n 217 (n 216 e e) (n 218 e e)) (n 234 (n 232 e e) e)))))
    (n 284
     (n 262
      (n 251
       (n 243 (n 239 (n 238 e e) (n 241 e e)) (n 247 (n 245 e e) (n 249 e e)))
       (n 258 (n 254 (n 252 e e) (n 256 e e)) (n 261 (n 259 e e) e)))
      (n 273
       (n 269 (n 265 (n 263 e e) (n 267 e e)) (n 272 (n 271 e e) e))
       (n 281 (n 276 (n 274 e e) (n 278 e e)) (n 283 (n 282 e e) e))))
     (n 319
      (n 295
       (n 291 (n 287 (n 285 e e) (n 289 e e)) (n 293 (n 292 e e) (n 294 e e)))
       (n 316 (n 298 (n 296 e e) (n 315 e e)) (n 318 (n 317 e e) e)))
      (n 343
       (n 328 (n 324 (n 323 e e) (n 327 e e)) (n 342 (n 329 e e) e))
       (n 349 (n 346 (n 345 e e) (n 348 e e)) (n 353 (n 351 e e) e))))))
   (n 467
    (n 397
     (n 378
      (n 367
       (n 361 (n 357 (n 356 e e) (n 359 e e)) (n 364 (n 362 e e) (n 365 e e)))
       (n 373 (n 371 (n 368 e e) (n 372 e e)) (n 376 (n 375 e e) e)))
      (n 387
       (n 383 (n 381 (n 379 e e) (n 382 e e)) (n 386 (n 384 e e) e))
       (n 393 (n 391 (n 389 e e) (n 392 e e)) (n 395 (n 394 e e) e))))
     (n 435
      (n 423
       (n 417 (n 412 (n 398 e e) (n 416 e e)) (n 419 (n 418 e e) (n 421 e e)))
       (n 429 (n 425 (n 424 e e) (n 427 e e)) (n 434 (n 432 e e) e)))
      (n 456
       (n 452 (n 438 (n 436 e e) (n 439 e e)) (n 454 (n 453 e e) e))
       (n 463 (n 458 (n 457 e e) (n 461 e e)) (n 465 (n 464 e e) e)))))
    (n 521
     (n 487
      (n 478
       (n 472 (n 469 (n 468 e e) (n 471 e e)) (n 475 (n 474 e e) (n 476 e e)))
       (n 483 (n 481 (n 479 e e) (n 482 e e)) (n 486 (n 485 e e) e)))
      (n 497
       (n 493 (n 491 (n 489 e e) (n 492 e e)) (n 496 (n 494 e e) e))
       (n 517 (n 512 (n 498 e e) (n 513 e e)) (n 519 (n 518 e e) e))))
     (n 545
      (n 534
       (n 528 (n 525 (n 524 e e) (n 526 e e)) (n 531 (n 529 e e) e))
       (n 539 (n 536 (n 535 e e) (n 537 e e)) (n 543 (n 542 e e) e)))
      (n 565
       (n 562 (n 547 (n 546 e e) (n 548 e e)) (n 564 (n 563 e e) e))
       (n 571 (n 568 (n 567 e e) (n 569 e e)) (n 574 (n 573 e e) e)))))))

def B3r : Tree :=
  (n 793
   (n 685
    (n 634
     (n 596
      (n 586
       (n 581 (n 578 (n 576 e e) (n 579 e e)) (n 584 (n 582 e e) (n 585 e e)))
       (n 592 (n 589 (n 587 e e) (n 591 e e)) (n 595 (n 593 e e) e)))
      (n 619
       (n 613 (n 598 (n 597 e e) (n 612 e e)) (n 618 (n 614 e e) e))
       (n 627 (n 625 (n 621 e e) (n 626 e e)) (n 631 (n 629 e e) e))))
     (n 656
      (n 646
       (n 638 (n 636 (n 635 e e) (n 637 e e)) (n 643 (n 641 e e) (n 645 e e)))
       (n 652 (n 648 (n 647 e e) (n 649 e e)) (n 654 (n 653 e e) e)))
      (n 675
       (n 672 (n 658 (n 657 e e) (n 659 e e)) (n 674 (n 673 e e) e))
       (n 681 (n 678 (n 676 e e) (n 679 e e)) (n 684 (n 683 e e) e)))))
    (n 741
     (n 719
      (n 696
       (n 691 (n 687 (n 686 e e) (n 689 e e)) (n 694 (n 692 e e) (n 695 e e)))
       (n 713 (n 698 (n 697 e e) (n 712 e e)) (n 715 (n 714 e e) e)))
      (n 731
       (n 726 (n 723 (n 721 e e) (n 724 e e)) (n 728 (n 727 e e) e))
       (n 737 (n 735 (n 732 e e) (n 736 e e)) (n 739 (n 738 e e) e))))
     (n 763
      (n 753
       (n 747 (n 745 (n 742 e e) (n 746 e e)) (n 749 (n 748 e e) (n 751 e e)))
       (n 758 (n 756 (n 754 e e) (n 757 e e)) (n 762 (n 759 e e) e)))
      (n 783
       (n 768 (n 765 (n 764 e e) (n 767 e e)) (n 782 (n 769 e e) e))
       (n 787 (n 785 (n 784 e e) (n 786 e e)) (n 791 (n 789 e e) e))))))
   (n 898
    (n 848
     (n 828
      (n 814
       (n 797 (n 795 (n 794 e e) (n 796 e e)) (n 812 (n 798 e e) (n 813 e e)))
       (n 823 (n 816 (n 815 e e) (n 821 e e)) (n 827 (n 825 e e) e)))
      (n 838
       (n 834 (n 831 (n 829 e e) (n 832 e e)) (n 837 (n 836 e e) e))
       (n 845 (n 841 (n 839 e e) (n 843 e e)) (n 847 (n 846 e e) e))))
     (n 869
      (n 859
       (n 854 (n 851 (n 849 e e) (n 852 e e)) (n 857 (n 856 e e) (n 858 e e)))
       (n 865 (n 863 (n 861 e e) (n 864 e e)) (n 868 (n 867 e e) e)))
      (n 879
       (n 875 (n 873 (n 872 e e) (n 874 e e)) (n 878 (n 876 e e) e))
       (n 895 (n 893 (n 892 e e) (n 894 e e)) (n 897 (n 896 e e) e)))))
    (n 951
     (n 931
      (n 921
       (n 915 (n 913 (n 912 e e) (n 914 e e)) (n 917 (n 916 e e) (n 919 e e)))
       (n 926 (n 924 (n 923 e e) (n 925 e e)) (n 929 (n 928 e e) e)))
      (n 941
       (n 937 (n 934 (n 932 e e) (n 935 e e)) (n 939 (n 938 e e) e))
       (n 947 (n 943 (n 942 e e) (n 946 e e)) (n 949 (n 948 e e) e))))
     (n 971
      (n 961
       (n 957 (n 953 (n 952 e e) (n 956 e e)) (n 959 (n 958 e e) e))
       (n 967 (n 964 (n 962 e e) (n 965 e e)) (n 969 (n 968 e e) e)))
      (n 982
       (n 976 (n 974 (n 973 e e) (n 975 e e)) (n 979 (n 978 e e) e))
       (n 986 (n 984 (n 983 e e) (n 985 e e)) (n 989 (n 987 e e) e)))))))

def B3 : Tree :=
  n 575 B3l B3r

def B4lll : Tree :=
  (n 1714
   (n 1487
    (n 1376
     (n 1293
      (n 1273
       (n 1262 (n 1259 (n 1251 e e) (n 1261 e e)) (n 1272 (n 1271 e e) e))
       (n 1284 (n 1282 (n 1281 e e) (n 1283 e e)) (n 1292 (n 1291 e e) e)))
      (n 1354
       (n 1317 (n 1295 (n 1294 e e) (n 1316 e e)) (n 1319 (n 1318 e e) e))
       (n 1367 (n 1361 (n 1356 e e) (n 1365 e e)) (n 1372 (n 1371 e e) e))))
     (n 1419
      (n 1391
       (n 1383 (n 1381 (n 1378 e e) (n 1382 e e)) (n 1389 (n 1387 e e) e))
       (n 1398 (n 1393 (n 1392 e e) (n 1394 e e)) (n 1418 (n 1417 e e) e)))
      (n 1475
       (n 1467 (n 1464 (n 1424 e e) (n 1465 e e)) (n 1471 (n 1468 e e) e))
       (n 1481 (n 1478 (n 1476 e e) (n 1479 e e)) (n 1486 (n 1482 e e) e)))))
    (n 1596
     (n 1535
      (n 1512
       (n 1493 (n 1491 (n 1489 e e) (n 1492 e e)) (n 1498 (n 1497 e e) e))
       (n 1525 (n 1519 (n 1518 e e) (n 1521 e e)) (n 1534 (n 1529 e e) e)))
      (n 1581
       (n 1576 (n 1574 (n 1536 e e) (n 1575 e e)) (n 1579 (n 1578 e e) e))
       (n 1589 (n 1586 (n 1585 e e) (n 1587 e e)) (n 1592 (n 1591 e e) e))))
     (n 1647
      (n 1626
       (n 1613 (n 1598 (n 1597 e e) (n 1612 e e)) (n 1621 (n 1619 e e) e))
       (n 1637 (n 1635 (n 1631 e e) (n 1636 e e)) (n 1646 (n 1645 e e) e)))
      (n 1691
       (n 1686 (n 1684 (n 1648 e e) (n 1685 e e)) (n 1689 (n 1687 e e) e))
       (n 1698 (n 1696 (n 1695 e e) (n 1697 e e)) (n 1713 (n 1712 e e) e))))))
   (n 1923
    (n 1823
     (n 1756
      (n 1741
       (n 1736 (n 1727 (n 1721 e e) (n 1731 e e)) (n 1738 (n 1737 e e) e))
       (n 1748 (n 1746 (n 1745 e e) (n 1747 e e)) (n 1754 (n 1749 e e) e)))
      (n 1797
       (n 1794 (n 1758 (n 1757 e e) (n 1759 e e)) (n 1796 (n 1795 e e) e))
       (n 1814 (n 1812 (n 1798 e e) (n 1813 e e)) (n 1821 (n 1815 e e) e))))
     (n 1857
      (n 1841
       (n 1837 (n 1831 (n 1828 e e) (n 1832 e e)) (n 1839 (n 1838 e e) e))
       (n 1849 (n 1847 (n 1846 e e) (n 1848 e e)) (n 1856 (n 1851 e e) e)))
      (n 1869
       (n 1865 (n 1859 (n 1858 e e) (n 1864 e e)) (n 1868 (n 1867 e e) e))
       (n 1915 (n 1913 (n 1912 e e) (n 1914 e e)) (n 1921 (n 1916 e e) e)))))
    (n 1979
     (n 1952
      (n 1939
       (n 1932 (n 1929 (n 1925 e e) (n 1931 e e)) (n 1938 (n 1934 e e) e))
       (n 1948 (n 1943 (n 1941 e e) (n 1947 e e)) (n 1951 (n 1949 e e) e)))
      (n 1967
       (n 1959 (n 1957 (n 1956 e e) (n 1958 e e)) (n 1965 (n 1961 e e) e))
       (n 1975 (n 1969 (n 1968 e e) (n 1974 e e)) (n 1978 (n 1976 e e) e))))
     (n 2192
      (n 2172
       (n 2161 (n 2151 (n 2149 e e) (n 2159 e e)) (n 2171 (n 2162 e e) e))
       (n 2183 (n 2181 (n 2173 e e) (n 2182 e e)) (n 2191 (n 2184 e e) e)))
      (n 2373
       (n 2329 (n 2194 (n 2193 e e) (n 2195 e e)) (n 2348 (n 2346 e e) e))
       (n 2381 (n 2379 (n 2375 e e) e) (n 2386 (n 2384 e e) e)))))))

def B4llr : Tree :=
  (n 2919
   (n 2721
    (n 2587
     (n 2496
      (n 2456
       (n 2434 (n 2395 (n 2392 e e) (n 2397 e e)) (n 2454 (n 2438 e e) e))
       (n 2478 (n 2472 (n 2458 e e) (n 2474 e e)) (n 2494 (n 2492 e e) e)))
      (n 2548
       (n 2528 (n 2519 (n 2498 e e) (n 2524 e e)) (n 2546 (n 2545 e e) e))
       (n 2568 (n 2565 (n 2564 e e) (n 2567 e e)) (n 2584 (n 2582 e e) e))))
     (n 2656
      (n 2621
       (n 2595 (n 2591 (n 2589 e e) (n 2593 e e)) (n 2612 (n 2597 e e) e))
       (n 2634 (n 2627 (n 2625 e e) (n 2629 e e)) (n 2654 (n 2638 e e) e)))
      (n 2679
       (n 2675 (n 2658 (n 2657 e e) (n 2674 e e)) (n 2678 (n 2676 e e) e))
       (n 2698 (n 2694 (n 2692 e e) (n 2697 e e)) (n 2713 (n 2712 e e) e)))))
    (n 2831
     (n 2768
      (n 2739
       (n 2731 (n 2726 (n 2724 e e) (n 2728 e e)) (n 2737 (n 2735 e e) e))
       (n 2764 (n 2747 (n 2742 e e) (n 2748 e e)) (n 2767 (n 2765 e e) e)))
      (n 2812
       (n 2786 (n 2784 (n 2769 e e) (n 2785 e e)) (n 2789 (n 2787 e e) e))
       (n 2825 (n 2814 (n 2813 e e) (n 2821 e e)) (n 2829 (n 2827 e e) e))))
     (n 2874
      (n 2847
       (n 2841 (n 2836 (n 2834 e e) (n 2838 e e)) (n 2845 (n 2843 e e) e))
       (n 2857 (n 2852 (n 2849 e e) (n 2854 e e)) (n 2859 (n 2858 e e) e)))
      (n 2896
       (n 2879 (n 2876 (n 2875 e e) (n 2878 e e)) (n 2895 (n 2894 e e) e))
       (n 2913 (n 2898 (n 2897 e e) (n 2912 e e)) (n 2915 (n 2914 e e) e))))))
   (n 3439
    (n 2987
     (n 2948
      (n 2932
       (n 2926 (n 2923 (n 2921 e e) (n 2924 e e)) (n 2931 (n 2928 e e) e))
       (n 2941 (n 2937 (n 2935 e e) (n 2939 e e)) (n 2946 (n 2942 e e) e)))
      (n 2964
       (n 2957 (n 2951 (n 2949 e e) (n 2953 e e)) (n 2962 (n 2959 e e) e))
       (n 2984 (n 2968 (n 2967 e e) (n 2969 e e)) (n 2986 (n 2985 e e) e))))
     (n 3273
      (n 3183
       (n 3172 (n 3161 (n 2989 e e) (n 3171 e e)) (n 3182 (n 3181 e e) e))
       (n 3194 (n 3192 (n 3191 e e) (n 3193 e e)) (n 3247 (n 3237 e e) e)))
      (n 3295
       (n 3285 (n 3281 (n 3274 e e) (n 3284 e e)) (n 3292 (n 3291 e e) e))
       (n 3435 (n 3424 (n 3296 e e) (n 3427 e e)) (n 3438 (n 3436 e e) e)))))
    (n 3593
     (n 3496
      (n 3482
       (n 3464 (n 3458 (n 3457 e e) (n 3463 e e)) (n 3469 (n 3468 e e) e))
       (n 3491 (n 3485 (n 3483 e e) (n 3486 e e)) (n 3494 (n 3493 e e) e)))
      (n 3565
       (n 3539 (n 3534 (n 3497 e e) (n 3537 e e)) (n 3547 (n 3545 e e) e))
       (n 3574 (n 3569 (n 3567 e e) (n 3573 e e)) (n 3592 (n 3578 e e) e))))
     (n 3679
      (n 3649
       (n 3629 (n 3596 (n 3595 e e) (n 3598 e e)) (n 3648 (n 3643 e e) e))
       (n 3675 (n 3657 (n 3656 e e) (n 3659 e e)) (n 3678 (n 3676 e e) e)))
      (n 3723
       (n 3689 (n 3684 (n 3683 e e) (n 3687 e e)) (n 3721 (n 3712 e e) e))
       (n 3732 (n 3727 (n 3724 e e) e) (n 3736 (n 3735 e e) e)))))))

def B4ll : Tree :=
  n 2391 B4lll B4llr

def B4lrl : Tree :=
  (n 4328
   (n 3937
    (n 3843
     (n 3793
      (n 3767
       (n 3757 (n 3753 (n 3739 e e) (n 3754 e e)) (n 3765 (n 3758 e e) e))
       (n 3786 (n 3769 (n 3768 e e) (n 3785 e e)) (n 3789 (n 3787 e e) e)))
      (n 3825
       (n 3812 (n 3797 (n 3794 e e) (n 3798 e e)) (n 3821 (n 3813 e e) e))
       (n 3836 (n 3831 (n 3828 e e) (n 3834 e e)) (n 3839 (n 3837 e e) e))))
     (n 3896
      (n 3868
       (n 3863 (n 3846 (n 3845 e e) (n 3848 e e)) (n 3867 (n 3864 e e) e))
       (n 3878 (n 3875 (n 3869 e e) (n 3876 e e)) (n 3895 (n 3879 e e) e)))
      (n 3921
       (n 3913 (n 3898 (n 3897 e e) (n 3912 e e)) (n 3919 (n 3914 e e) e))
       (n 3931 (n 3926 (n 3925 e e) (n 3929 e e)) (n 3935 (n 3934 e e) e)))))
    (n 4186
     (n 3978
      (n 3952
       (n 3946 (n 3941 (n 3938 e e) (n 3943 e e)) (n 3949 (n 3947 e e) e))
       (n 3959 (n 3956 (n 3953 e e) (n 3958 e e)) (n 3974 (n 3973 e e) e)))
      (n 4164
       (n 3987 (n 3985 (n 3979 e e) (n 3986 e e)) (n 4129 (n 3989 e e) e))
       (n 4179 (n 4171 (n 4168 e e) (n 4175 e e)) (n 4182 (n 4181 e e) e))))
     (n 4256
      (n 4241
       (n 4197 (n 4192 (n 4191 e e) (n 4193 e e)) (n 4238 (n 4237 e e) e))
       (n 4249 (n 4245 (n 4243 e e) (n 4247 e e)) (n 4254 (n 4252 e e) e)))
      (n 4278
       (n 4273 (n 4259 (n 4258 e e) (n 4272 e e)) (n 4276 (n 4274 e e) e))
       (n 4296 (n 4294 (n 4292 e e) (n 4295 e e)) (n 4327 (n 4298 e e) e))))))
   (n 4656
    (n 4537
     (n 4384
      (n 4357
       (n 4349 (n 4346 (n 4342 e e) (n 4348 e e)) (n 4353 (n 4351 e e) e))
       (n 4368 (n 4362 (n 4359 e e) (n 4364 e e)) (n 4383 (n 4382 e e) e)))
      (n 4524
       (n 4394 (n 4391 (n 4386 e e) (n 4393 e e)) (n 4397 (n 4395 e e) e))
       (n 4529 (n 4526 (n 4525 e e) (n 4528 e e)) (n 4535 (n 4531 e e) e))))
     (n 4582
      (n 4568
       (n 4547 (n 4542 (n 4539 e e) (n 4546 e e)) (n 4562 (n 4548 e e) e))
       (n 4574 (n 4571 (n 4569 e e) (n 4573 e e)) (n 4579 (n 4575 e e) e)))
      (n 4638
       (n 4614 (n 4585 (n 4584 e e) (n 4586 e e)) (n 4634 (n 4618 e e) e))
       (n 4647 (n 4643 (n 4641 e e) (n 4645 e e)) (n 4652 (n 4649 e e) e)))))
    (n 4751
     (n 4695
      (n 4683
       (n 4676 (n 4659 (n 4658 e e) (n 4672 e e)) (n 4681 (n 4678 e e) e))
       (n 4689 (n 4685 (n 4684 e e) (n 4687 e e)) (n 4694 (n 4692 e e) e)))
      (n 4727
       (n 4719 (n 4698 (n 4696 e e) (n 4715 e e)) (n 4724 (n 4723 e e) e))
       (n 4746 (n 4742 (n 4728 e e) (n 4745 e e)) (n 4749 (n 4748 e e) e))))
     (n 4794
      (n 4768
       (n 4759 (n 4754 (n 4753 e e) (n 4757 e e)) (n 4767 (n 4762 e e) e))
       (n 4789 (n 4786 (n 4782 e e) (n 4787 e e)) (n 4793 (n 4791 e e) e)))
      (n 4825
       (n 4816 (n 4797 (n 4795 e e) (n 4812 e e)) (n 4823 (n 4821 e e) e))
       (n 4832 (n 4829 (n 4827 e e) e) (n 4836 (n 4834 e e) e)))))))

def B4lrr : Tree :=
  (n 5453
   (n 5174
    (n 4929
     (n 4879
      (n 4864
       (n 4858 (n 4854 (n 4852 e e) (n 4856 e e)) (n 4863 (n 4861 e e) e))
       (n 4872 (n 4867 (n 4865 e e) (n 4869 e e)) (n 4878 (n 4876 e e) e)))
      (n 4917
       (n 4898 (n 4896 (n 4892 e e) (n 4897 e e)) (n 4913 (n 4912 e e) e))
       (n 4925 (n 4921 (n 4919 e e) (n 4924 e e)) (n 4928 (n 4926 e e) e))))
     (n 4968
      (n 4943
       (n 4937 (n 4934 (n 4931 e e) (n 4935 e e)) (n 4942 (n 4939 e e) e))
       (n 4962 (n 4947 (n 4946 e e) (n 4948 e e)) (n 4965 (n 4964 e e) e)))
      (n 4982
       (n 4974 (n 4971 (n 4969 e e) (n 4973 e e)) (n 4979 (n 4975 e e) e))
       (n 5129 (n 4987 (n 4986 e e) (n 4989 e e)) (n 5136 (n 5135 e e) e)))))
    (n 5295
     (n 5254
      (n 5192
       (n 5185 (n 5179 (n 5175 e e) (n 5181 e e)) (n 5191 (n 5186 e e) e))
       (n 5245 (n 5197 (n 5196 e e) (n 5219 e e)) (n 5251 (n 5249 e e) e)))
      (n 5283
       (n 5265 (n 5259 (n 5256 e e) (n 5262 e e)) (n 5282 (n 5267 e e) e))
       (n 5291 (n 5287 (n 5284 e e) (n 5289 e e)) (n 5294 (n 5293 e e) e))))
     (n 5373
      (n 5354
       (n 5343 (n 5315 (n 5298 e e) (n 5316 e e)) (n 5351 (n 5349 e e) e))
       (n 5365 (n 5359 (n 5356 e e) (n 5361 e e)) (n 5372 (n 5367 e e) e)))
      (n 5398
       (n 5393 (n 5378 (n 5376 e e) (n 5392 e e)) (n 5395 (n 5394 e e) e))
       (n 5438 (n 5425 (n 5424 e e) (n 5429 e e)) (n 5452 (n 5439 e e) e))))))
   (n 5758
    (n 5657
     (n 5486
      (n 5471
       (n 5464 (n 5458 (n 5457 e e) (n 5461 e e)) (n 5469 (n 5468 e e) e))
       (n 5482 (n 5475 (n 5474 e e) (n 5479 e e)) (n 5485 (n 5483 e e) e)))
      (n 5637
       (n 5631 (n 5626 (n 5625 e e) (n 5627 e e)) (n 5636 (n 5635 e e) e))
       (n 5649 (n 5646 (n 5641 e e) (n 5648 e e)) (n 5653 (n 5652 e e) e))))
     (n 5697
      (n 5684
       (n 5673 (n 5659 (n 5658 e e) (n 5672 e e)) (n 5681 (n 5679 e e) e))
       (n 5694 (n 5686 (n 5685 e e) (n 5691 e e)) (n 5696 (n 5695 e e) e)))
      (n 5741
       (n 5732 (n 5715 (n 5714 e e) (n 5719 e e)) (n 5738 (n 5737 e e) e))
       (n 5751 (n 5747 (n 5745 e e) (n 5749 e e)) (n 5756 (n 5754 e e) e)))))
    (n 5857
     (n 5798
      (n 5783
       (n 5767 (n 5762 (n 5759 e e) (n 5763 e e)) (n 5782 (n 5769 e e) e))
       (n 5794 (n 5789 (n 5787 e e) (n 5791 e e)) (n 5796 (n 5795 e e) e)))
      (n 5843
       (n 5827 (n 5816 (n 5815 e e) (n 5823 e e)) (n 5829 (n 5828 e e) e))
       (n 5851 (n 5846 (n 5845 e e) (n 5848 e e)) (n 5856 (n 5854 e e) e))))
     (n 5912
      (n 5873
       (n 5865 (n 5861 (n 5859 e e) (n 5864 e e)) (n 5872 (n 5868 e e) e))
       (n 5893 (n 5879 (n 5878 e e) (n 5892 e e)) (n 5898 (n 5897 e e) e)))
      (n 5925
       (n 5921 (n 5917 (n 5916 e e) (n 5919 e e)) (n 5924 (n 5923 e e) e))
       (n 5934 (n 5932 (n 5929 e e) e) (n 5938 (n 5935 e e) e)))))))

def B4lr : Tree :=
  n 4838 B4lrl B4lrr

def B4l : Tree :=
  n 3738 B4ll B4lr

def B4rll : Tree :=
  (n 6571
   (n 6361
    (n 6184
     (n 5976
      (n 5964
       (n 5957 (n 5953 (n 5952 e e) (n 5956 e e)) (n 5961 (n 5958 e e) e))
       (n 5971 (n 5967 (n 5965 e e) (n 5969 e e)) (n 5975 (n 5974 e e) e)))
      (n 6131
       (n 5983 (n 5979 (n 5978 e e) (n 5982 e e)) (n 5989 (n 5987 e e) e))
       (n 6146 (n 6136 (n 6135 e e) (n 6137 e e)) (n 6148 (n 6147 e e) e))))
     (n 6278
      (n 6254
       (n 6195 (n 6186 (n 6185 e e) (n 6191 e e)) (n 6197 (n 6196 e e) e))
       (n 6267 (n 6261 (n 6256 e e) (n 6265 e e)) (n 6276 (n 6272 e e) e)))
      (n 6317
       (n 6298 (n 6293 (n 6292 e e) (n 6294 e e)) (n 6316 (n 6315 e e) e))
       (n 6351 (n 6348 (n 6343 e e) (n 6349 e e)) (n 6359 (n 6356 e e) e)))))
    (n 6476
     (n 6418
      (n 6382
       (n 6373 (n 6367 (n 6365 e e) (n 6371 e e)) (n 6378 (n 6376 e e) e))
       (n 6389 (n 6384 (n 6383 e e) (n 6387 e e)) (n 6417 (n 6416 e e) e)))
      (n 6458
       (n 6439 (n 6434 (n 6432 e e) (n 6438 e e)) (n 6454 (n 6452 e e) e))
       (n 6469 (n 6465 (n 6461 e e) (n 6467 e e)) (n 6474 (n 6471 e e) e))))
     (n 6526
      (n 6492
       (n 6485 (n 6481 (n 6478 e e) (n 6483 e e)) (n 6489 (n 6487 e e) e))
       (n 6498 (n 6494 (n 6493 e e) (n 6496 e e)) (n 6525 (n 6524 e e) e)))
      (n 6542
       (n 6536 (n 6531 (n 6528 e e) (n 6535 e e)) (n 6539 (n 6537 e e) e))
       (n 6564 (n 6562 (n 6548 e e) (n 6563 e e)) (n 6569 (n 6568 e e) e))))))
   (n 6856
    (n 6759
     (n 6727
      (n 6591
       (n 6584 (n 6579 (n 6575 e e) (n 6581 e e)) (n 6586 (n 6585 e e) e))
       (n 6597 (n 6595 (n 6593 e e) (n 6596 e e)) (n 6726 (n 6724 e e) e)))
      (n 6739
       (n 6736 (n 6731 (n 6728 e e) (n 6735 e e)) (n 6738 (n 6737 e e) e))
       (n 6748 (n 6746 (n 6741 e e) (n 6747 e e)) (n 6757 (n 6751 e e) e))))
     (n 6815
      (n 6783
       (n 6768 (n 6763 (n 6762 e e) (n 6764 e e)) (n 6782 (n 6769 e e) e))
       (n 6796 (n 6791 (n 6784 e e) (n 6795 e e)) (n 6814 (n 6797 e e) e)))
      (n 6841
       (n 6837 (n 6832 (n 6816 e e) (n 6834 e e)) (n 6839 (n 6838 e e) e))
       (n 6849 (n 6845 (n 6843 e e) (n 6847 e e)) (n 6854 (n 6851 e e) e)))))
    (n 6953
     (n 6915
      (n 6873
       (n 6867 (n 6861 (n 6858 e e) (n 6865 e e)) (n 6872 (n 6869 e e) e))
       (n 6893 (n 6878 (n 6874 e e) (n 6892 e e)) (n 6898 (n 6894 e e) e)))
      (n 6929
       (n 6923 (n 6917 (n 6916 e e) (n 6919 e e)) (n 6928 (n 6924 e e) e))
       (n 6948 (n 6943 (n 6942 e e) (n 6946 e e)) (n 6951 (n 6949 e e) e))))
     (n 6983
      (n 6967
       (n 6961 (n 6957 (n 6956 e e) (n 6959 e e)) (n 6965 (n 6964 e e) e))
       (n 6976 (n 6971 (n 6968 e e) (n 6975 e e)) (n 6982 (n 6979 e e) e)))
      (n 7141
       (n 7136 (n 6989 (n 6984 e e) (n 7131 e e)) (n 7138 (n 7137 e e) e))
       (n 7148 (n 7147 (n 7146 e e) e) (n 7157 (n 7149 e e) e)))))))

def B4rlr : Tree :=
  (n 7629
   (n 7418
    (n 7324
     (n 7271
      (n 7239
       (n 7196 (n 7194 (n 7159 e e) (n 7195 e e)) (n 7234 (n 7197 e e) e))
       (n 7265 (n 7247 (n 7243 e e) (n 7262 e e)) (n 7269 (n 7267 e e) e)))
      (n 7285
       (n 7278 (n 7274 (n 7273 e e) (n 7276 e e)) (n 7284 (n 7282 e e) e))
       (n 7317 (n 7289 (n 7287 e e) (n 7316 e e)) (n 7323 (n 7318 e e) e))))
     (n 7378
      (n 7365
       (n 7356 (n 7353 (n 7329 e e) (n 7354 e e)) (n 7361 (n 7357 e e) e))
       (n 7372 (n 7368 (n 7367 e e) (n 7371 e e)) (n 7376 (n 7375 e e) e)))
      (n 7392
       (n 7386 (n 7381 (n 7379 e e) (n 7383 e e)) (n 7389 (n 7387 e e) e))
       (n 7398 (n 7394 (n 7393 e e) (n 7397 e e)) (n 7417 (n 7416 e e) e)))))
    (n 7518
     (n 7476
      (n 7461
       (n 7427 (n 7423 (n 7419 e e) (n 7424 e e)) (n 7454 (n 7453 e e) e))
       (n 7471 (n 7467 (n 7464 e e) (n 7468 e e)) (n 7475 (n 7472 e e) e)))
      (n 7489
       (n 7482 (n 7479 (n 7478 e e) (n 7481 e e)) (n 7487 (n 7486 e e) e))
       (n 7497 (n 7493 (n 7491 e e) (n 7494 e e)) (n 7517 (n 7498 e e) e))))
     (n 7578
      (n 7563
       (n 7543 (n 7534 (n 7519 e e) (n 7537 e e)) (n 7562 (n 7545 e e) e))
       (n 7573 (n 7569 (n 7565 e e) (n 7571 e e)) (n 7576 (n 7574 e e) e)))
      (n 7592
       (n 7587 (n 7582 (n 7581 e e) (n 7585 e e)) (n 7591 (n 7589 e e) e))
       (n 7625 (n 7596 (n 7595 e e) (n 7598 e e)) (n 7627 (n 7626 e e) e))))))
   (n 7893
    (n 7827
     (n 7673
      (n 7646
       (n 7637 (n 7635 (n 7631 e e) (n 7636 e e)) (n 7641 (n 7638 e e) e))
       (n 7653 (n 7648 (n 7647 e e) (n 7652 e e)) (n 7672 (n 7659 e e) e)))
      (n 7686
       (n 7681 (n 7675 (n 7674 e e) (n 7679 e e)) (n 7684 (n 7683 e e) e))
       (n 7696 (n 7692 (n 7691 e e) (n 7695 e e)) (n 7825 (n 7697 e e) e))))
     (n 7852
      (n 7839
       (n 7836 (n 7829 (n 7828 e e) (n 7831 e e)) (n 7838 (n 7837 e e) e))
       (n 7848 (n 7846 (n 7841 e e) (n 7847 e e)) (n 7851 (n 7849 e e) e)))
      (n 7868
       (n 7861 (n 7858 (n 7857 e e) (n 7859 e e)) (n 7864 (n 7863 e e) e))
       (n 7875 (n 7873 (n 7872 e e) (n 7874 e e)) (n 7892 (n 7879 e e) e)))))
    (n 7973
     (n 7943
      (n 7919
       (n 7915 (n 7895 (n 7894 e e) (n 7914 e e)) (n 7917 (n 7916 e e) e))
       (n 7938 (n 7934 (n 7932 e e) (n 7937 e e)) (n 7941 (n 7939 e e) e)))
      (n 7959
       (n 7952 (n 7949 (n 7947 e e) (n 7951 e e)) (n 7958 (n 7956 e e) e))
       (n 7967 (n 7962 (n 7961 e e) (n 7965 e e)) (n 7971 (n 7969 e e) e))))
     (n 8146
      (n 7985
       (n 7982 (n 7976 (n 7974 e e) (n 7978 e e)) (n 7984 (n 7983 e e) e))
       (n 8138 (n 8131 (n 7989 e e) (n 8137 e e)) (n 8141 (n 8139 e e) e)))
      (n 8159
       (n 8151 (n 8148 (n 8147 e e) (n 8149 e e)) (n 8158 (n 8157 e e) e))
       (n 8169 (n 8168 (n 8164 e e) e) (n 8252 (n 8234 e e) e)))))))

def B4rl : Tree :=
  n 7158 B4rll B4rlr

def B4rrl : Tree :=
  (n 8645
   (n 8463
    (n 8371
     (n 8296
      (n 8281
       (n 8274 (n 8258 (n 8256 e e) (n 8272 e e)) (n 8278 (n 8276 e e) e))
       (n 8289 (n 8285 (n 8283 e e) (n 8287 e e)) (n 8294 (n 8292 e e) e)))
      (n 8343
       (n 8319 (n 8317 (n 8298 e e) (n 8318 e e)) (n 8342 (n 8324 e e) e))
       (n 8364 (n 8346 (n 8345 e e) (n 8362 e e)) (n 8368 (n 8367 e e) e))))
     (n 8395
      (n 8382
       (n 8378 (n 8375 (n 8373 e e) (n 8376 e e)) (n 8381 (n 8379 e e) e))
       (n 8389 (n 8386 (n 8384 e e) (n 8387 e e)) (n 8393 (n 8391 e e) e)))
      (n 8432
       (n 8417 (n 8398 (n 8397 e e) (n 8416 e e)) (n 8419 (n 8418 e e) e))
       (n 8454 (n 8436 (n 8434 e e) (n 8452 e e)) (n 8461 (n 8456 e e) e)))))
    (n 8546
     (n 8491
      (n 8476
       (n 8471 (n 8467 (n 8465 e e) (n 8469 e e)) (n 8474 (n 8472 e e) e))
       (n 8485 (n 8481 (n 8478 e e) (n 8483 e e)) (n 8489 (n 8487 e e) e)))
      (n 8519
       (n 8498 (n 8494 (n 8492 e e) (n 8496 e e)) (n 8518 (n 8517 e e) e))
       (n 8542 (n 8528 (n 8524 e e) (n 8529 e e)) (n 8545 (n 8543 e e) e))))
     (n 8589
      (n 8578
       (n 8571 (n 8564 (n 8562 e e) (n 8565 e e)) (n 8575 (n 8573 e e) e))
       (n 8584 (n 8581 (n 8579 e e) (n 8582 e e)) (n 8587 (n 8586 e e) e)))
      (n 8618
       (n 8597 (n 8593 (n 8591 e e) (n 8595 e e)) (n 8614 (n 8598 e e) e))
       (n 8638 (n 8634 (n 8619 e e) (n 8637 e e)) (n 8643 (n 8641 e e) e))))))
   (n 8928
    (n 8738
     (n 8689
      (n 8673
       (n 8654 (n 8649 (n 8647 e e) (n 8652 e e)) (n 8672 (n 8656 e e) e))
       (n 8683 (n 8676 (n 8674 e e) (n 8681 e e)) (n 8687 (n 8685 e e) e)))
      (n 8726
       (n 8696 (n 8692 (n 8691 e e) (n 8694 e e)) (n 8724 (n 8698 e e) e))
       (n 8735 (n 8728 (n 8727 e e) (n 8731 e e)) (n 8737 (n 8736 e e) e))))
     (n 8763
      (n 8749
       (n 8746 (n 8741 (n 8739 e e) (n 8742 e e)) (n 8748 (n 8747 e e) e))
       (n 8758 (n 8753 (n 8751 e e) (n 8757 e e)) (n 8762 (n 8759 e e) e)))
      (n 8791
       (n 8784 (n 8782 (n 8764 e e) (n 8783 e e)) (n 8786 (n 8785 e e) e))
       (n 8924 (n 8795 (n 8793 e e) (n 8797 e e)) (n 8926 (n 8925 e e) e)))))
    (n 8983
     (n 8953
      (n 8941
       (n 8937 (n 8931 (n 8929 e e) (n 8935 e e)) (n 8939 (n 8938 e e) e))
       (n 8948 (n 8946 (n 8942 e e) (n 8947 e e)) (n 8951 (n 8949 e e) e)))
      (n 8968
       (n 8961 (n 8958 (n 8957 e e) (n 8959 e e)) (n 8964 (n 8962 e e) e))
       (n 8975 (n 8971 (n 8969 e e) (n 8973 e e)) (n 8982 (n 8979 e e) e))))
     (n 9152
      (n 9138
       (n 9125 (n 8985 (n 8984 e e) (n 8986 e e)) (n 9131 (n 9129 e e) e))
       (n 9148 (n 9141 (n 9139 e e) (n 9147 e e)) (n 9151 (n 9149 e e) e)))
      (n 9174
       (n 9161 (n 9158 (n 9157 e e) (n 9159 e e)) (n 9169 (n 9168 e e) e))
       (n 9192 (n 9179 (n 9175 e e) e) (n 9194 (n 9193 e e) e)))))))

def B4rrr : Tree :=
  (n 9578
   (n 9397
    (n 9296
     (n 9259
      (n 9237
       (n 9215 (n 9197 (n 9196 e e) (n 9214 e e)) (n 9232 (n 9219 e e) e))
       (n 9251 (n 9245 (n 9239 e e) (n 9249 e e)) (n 9258 (n 9254 e e) e)))
      (n 9285
       (n 9269 (n 9263 (n 9262 e e) (n 9267 e e)) (n 9284 (n 9282 e e) e))
       (n 9293 (n 9289 (n 9287 e e) (n 9291 e e)) (n 9295 (n 9294 e e) e))))
     (n 9372
      (n 9345
       (n 9327 (n 9318 (n 9298 e e) (n 9319 e e)) (n 9343 (n 9329 e e) e))
       (n 9354 (n 9349 (n 9346 e e) (n 9353 e e)) (n 9359 (n 9356 e e) e)))
      (n 9386
       (n 9379 (n 9376 (n 9373 e e) (n 9378 e e)) (n 9383 (n 9381 e e) e))
       (n 9392 (n 9389 (n 9387 e e) (n 9391 e e)) (n 9395 (n 9394 e e) e)))))
    (n 9491
     (n 9464
      (n 9425
       (n 9418 (n 9412 (n 9398 e e) (n 9417 e e)) (n 9424 (n 9419 e e) e))
       (n 9436 (n 9434 (n 9429 e e) (n 9435 e e)) (n 9463 (n 9439 e e) e)))
      (n 9478
       (n 9471 (n 9468 (n 9465 e e) (n 9469 e e)) (n 9475 (n 9474 e e) e))
       (n 9486 (n 9481 (n 9479 e e) (n 9482 e e)) (n 9489 (n 9487 e e) e))))
     (n 9534
      (n 9517
       (n 9497 (n 9493 (n 9492 e e) (n 9496 e e)) (n 9512 (n 9498 e e) e))
       (n 9524 (n 9519 (n 9518 e e) (n 9521 e e)) (n 9529 (n 9525 e e) e)))
      (n 9567
       (n 9563 (n 9536 (n 9535 e e) (n 9539 e e)) (n 9565 (n 9564 e e) e))
       (n 9574 (n 9571 (n 9569 e e) e) (n 9576 (n 9575 e e) e))))))
   (n 9756
    (n 9673
     (n 9619
      (n 9591
       (n 9585 (n 9581 (n 9579 e e) (n 9582 e e)) (n 9589 (n 9587 e e) e))
       (n 9597 (n 9593 (n 9592 e e) (n 9596 e e)) (n 9618 (n 9598 e e) e)))
      (n 9649
       (n 9645 (n 9629 (n 9627 e e) (n 9643 e e)) (n 9648 (n 9646 e e) e))
       (n 9657 (n 9654 (n 9653 e e) (n 9656 e e)) (n 9672 (n 9659 e e) e))))
     (n 9698
      (n 9686
       (n 9681 (n 9676 (n 9675 e e) (n 9679 e e)) (n 9684 (n 9683 e e) e))
       (n 9694 (n 9691 (n 9689 e e) (n 9692 e e)) (n 9697 (n 9695 e e) e)))
      (n 9739
       (n 9732 (n 9715 (n 9714 e e) (n 9719 e e)) (n 9738 (n 9737 e e) e))
       (n 9749 (n 9745 (n 9741 e e) (n 9747 e e)) (n 9754 (n 9751 e e) e)))))
    (n 9839
     (n 9791
      (n 9769
       (n 9763 (n 9759 (n 9758 e e) (n 9762 e e)) (n 9767 (n 9765 e e) e))
       (n 9785 (n 9783 (n 9782 e e) (n 9784 e e)) (n 9789 (n 9787 e e) e)))
      (n 9827
       (n 9796 (n 9794 (n 9793 e e) (n 9795 e e)) (n 9825 (n 9798 e e) e))
       (n 9836 (n 9829 (n 9828 e e) (n 9831 e e)) (n 9838 (n 9837 e e) e))))
     (n 9868
      (n 9852
       (n 9848 (n 9846 (n 9841 e e) (n 9847 e e)) (n 9851 (n 9849 e e) e))
       (n 9861 (n 9858 (n 9857 e e) (n 9859 e e)) (n 9864 (n 9863 e e) e)))
      (n 9892
       (n 9874 (n 9872 (n 9869 e e) (n 9873 e e)) (n 9879 (n 9875 e e) e))
       (n 9895 (n 9894 (n 9893 e e) e) (n 9897 (n 9896 e e) e)))))))

def B4rr : Tree :=
  n 9195 B4rrl B4rrr

def B4r : Tree :=
  n 8254 B4rl B4rr

def B4 : Tree :=
  n 5939 B4l B4r

def B5lll : Tree :=
  (n 17471
   (n 15294
    (n 13913
     (n 13676
      (n 12931
       (n 12831
        (n 12812 (n 12721 (n 12712 e e) e) (n 12821 (n 12813 e e) e))
        (n 12914 (n 12913 (n 12912 e e) e) (n 12921 e e)))
       (n 13182
        (n 13171 (n 12949 (n 12941 e e) e) (n 13181 e e))
        (n 13193 (n 13192 (n 13191 e e) e) (n 13656 e e))))
      (n 13825
       (n 13786
        (n 13767 (n 13724 (n 13678 e e) e) (n 13768 e e))
        (n 13812 (n 13789 (n 13787 e e) e) (n 13821 e e)))
       (n 13879
        (n 13876 (n 13836 (n 13834 e e) e) (n 13878 e e))
        (n 13898 (n 13897 (n 13896 e e) e) (n 13912 e e)))))
     (n 14864
      (n 14181
       (n 13937
        (n 13926 (n 13921 (n 13919 e e) e) (n 13935 (n 13931 e e) e))
        (n 13987 (n 13986 (n 13946 e e) e) (n 13989 e e)))
       (n 14754
        (n 14659 (n 14192 (n 14191 e e) e) (n 14684 e e))
        (n 14789 (n 14787 (n 14767 e e) e) (n 14794 e e))))
      (n 14934
       (n 14912
        (n 14897 (n 14879 (n 14878 e e) e) (n 14898 e e))
        (n 14925 (n 14921 (n 14919 e e) e) (n 14929 e e)))
       (n 15186
        (n 14987 (n 14974 (n 14935 e e) e) (n 14989 e e))
        (n 15254 (n 15197 (n 15191 e e) e) (n 15256 e e))))))
    (n 16461
     (n 15924
      (n 15854
       (n 15762
        (n 15359 (n 15351 (n 15298 e e) e) (n 15759 (n 15751 e e) e))
        (n 15795 (n 15791 (n 15782 e e) e) (n 15816 e e)))
       (n 15878
        (n 15865 (n 15861 (n 15856 e e) e) (n 15872 e e))
        (n 15917 (n 15898 (n 15892 e e) e) (n 15919 e e))))
      (n 16197
       (n 15979
        (n 15971 (n 15965 (n 15964 e e) e) (n 15975 e e))
        (n 16136 (n 15989 (n 15982 e e) e) (n 16196 e e)))
       (n 16361
        (n 16316 (n 16267 (n 16265 e e) e) (n 16356 e e))
        (n 16376 (n 16367 (n 16365 e e) e) (n 16378 e e)))))
     (n 17131
      (n 16919
       (n 16873
        (n 16861 (n 16851 (n 16471 e e) e) (n 16872 e e))
        (n 16916 (n 16893 (n 16892 e e) e) (n 16917 e e)))
       (n 16971
        (n 16965 (n 16961 (n 16956 e e) e) (n 16967 e e))
        (n 16983 (n 16982 (n 16976 e e) e) (n 16989 e e))))
      (n 17376
       (n 17276
        (n 17147 (n 17146 (n 17137 e e) e) (n 17148 e e))
        (n 17367 (n 17317 (n 17278 e e) e) (n 17371 e e)))
       (n 17417
        (n 17389 (n 17387 (n 17378 e e) e) (n 17416 e e))
        (n 17461 (n 17454 (n 17418 e e) e) (n 17467 e e)))))))
   (n 19254
    (n 18398
     (n 18138
      (n 17591
       (n 17494
        (n 17481 (n 17478 (n 17476 e e) e) (n 17489 (n 17487 e e) e))
        (n 17571 (n 17562 (n 17498 e e) e) (n 17581 e e)))
       (n 17971
        (n 17959 (n 17951 (n 17595 e e) e) (n 17961 e e))
        (n 17984 (n 17983 (n 17982 e e) e) (n 18131 e e))))
      (n 18289
       (n 18157
        (n 18148 (n 18147 (n 18141 e e) e) (n 18149 e e))
        (n 18285 (n 18159 (n 18158 e e) e) (n 18287 e e)))
       (n 18381
        (n 18378 (n 18376 (n 18318 e e) e) (n 18379 e e))
        (n 18389 (n 18387 (n 18386 e e) e) (n 18397 e e)))))
     (n 18589
      (n 18498
       (n 18478
        (n 18419 (n 18418 (n 18417 e e) e) (n 18471 e e))
        (n 18489 (n 18487 (n 18481 e e) e) (n 18491 e e)))
       (n 18571
        (n 18519 (n 18518 (n 18517 e e) e) (n 18565 e e))
        (n 18582 (n 18581 (n 18578 e e) e) (n 18587 e e))))
      (n 19139
       (n 18681
        (n 18672 (n 18598 (n 18591 e e) e) (n 18673 e e))
        (n 18692 (n 18691 (n 18683 e e) e) (n 19131 e e)))
       (n 19157
        (n 19149 (n 19148 (n 19141 e e) e) (n 19151 e e))
        (n 19168 (n 19159 (n 19158 e e) e) (n 19169 e e))))))
    (n 19593
     (n 19481
      (n 19391
       (n 19345
        (n 19296 (n 19294 (n 19258 e e) e) (n 19319 (n 19298 e e) e))
        (n 19387 (n 19386 (n 19346 e e) e) (n 19389 e e)))
       (n 19419
        (n 19398 (n 19397 (n 19395 e e) e) (n 19418 e e))
        (n 19474 (n 19436 (n 19434 e e) e) (n 19478 e e))))
      (n 19524
       (n 19496
        (n 19491 (n 19489 (n 19487 e e) e) (n 19492 e e))
        (n 19518 (n 19517 (n 19498 e e) e) (n 19519 e e)))
       (n 19579
        (n 19571 (n 19565 (n 19564 e e) e) (n 19575 e e))
        (n 19589 (n 19582 (n 19581 e e) e) (n 19591 e e)))))
     (n 19783
      (n 19683
       (n 19654
        (n 19618 (n 19598 (n 19597 e e) e) (n 19619 e e))
        (n 19676 (n 19672 (n 19656 e e) e) (n 19681 e e)))
       (n 19698
        (n 19692 (n 19691 (n 19689 e e) e) (n 19694 e e))
        (n 19762 (n 19759 (n 19751 e e) e) (n 19782 e e))))
      (n 21831
       (n 21712
        (n 19793 (n 19791 (n 19784 e e) e) (n 19795 e e))
        (n 21813 (n 21812 (n 21721 e e) e) (n 21821 e e)))
       (n 21931
        (n 21914 (n 21913 (n 21912 e e) e) (n 21921 e e))
        (n 21959 (n 21949 (n 21941 e e) e) (n 23738 e e))))))))

def B5llr : Tree :=
  (n 29859
   (n 28478
    (n 26975
     (n 25958
      (n 24968
       (n 24924
        (n 24384 (n 23979 (n 23956 e e) e) (n 24748 (n 24584 e e) e))
        (n 24948 (n 24946 (n 24928 e e) e) (n 24964 e e)))
       (n 25848
        (n 25684 (n 25659 (n 25284 e e) e) (n 25846 e e))
        (n 25938 (n 25934 (n 25879 e e) e) (n 25956 e e))))
      (n 26584
       (n 26294
        (n 26254 (n 25978 (n 25974 e e) e) (n 26278 e e))
        (n 26562 (n 26384 (n 26298 e e) e) (n 26571 e e)))
       (n 26791
        (n 26762 (n 26759 (n 26751 e e) e) (n 26782 e e))
        (n 26946 (n 26929 (n 26795 e e) e) (n 26948 e e)))))
     (n 27851
      (n 27394
       (n 27289
        (n 27284 (n 27267 (n 26979 e e) e) (n 27287 e e))
        (n 27372 (n 27356 (n 27354 e e) e) (n 27378 e e)))
       (n 27673
        (n 27479 (n 27475 (n 27398 e e) e) (n 27672 e e))
        (n 27691 (n 27684 (n 27681 e e) e) (n 27695 e e))))
      (n 28278
       (n 27892
        (n 27872 (n 27861 (n 27859 e e) e) (n 27873 e e))
        (n 28254 (n 28131 (n 27893 e e) e) (n 28256 e e)))
       (n 28387
        (n 28382 (n 28298 (n 28294 e e) e) (n 28384 e e))
        (n 28454 (n 28434 (n 28389 e e) e) (n 28474 e e))))))
    (n 29329
     (n 28951
      (n 28597
       (n 28581
        (n 28498 (n 28494 (n 28492 e e) e) (n 28579 (n 28575 e e) e))
        (n 28591 (n 28586 (n 28584 e e) e) (n 28595 e e)))
       (n 28783
        (n 28762 (n 28759 (n 28751 e e) e) (n 28782 e e))
        (n 28795 (n 28791 (n 28784 e e) e) (n 28949 e e))))
      (n 29159
       (n 28983
        (n 28971 (n 28961 (n 28959 e e) e) (n 28982 e e))
        (n 29141 (n 29131 (n 28984 e e) e) (n 29149 e e)))
       (n 29239
        (n 29196 (n 29195 (n 29194 e e) e) (n 29197 e e))
        (n 29287 (n 29284 (n 29269 e e) e) (n 29289 e e)))))
     (n 29574
      (n 29419
       (n 29379
        (n 29376 (n 29356 (n 29354 e e) e) (n 29378 e e))
        (n 29397 (n 29394 (n 29392 e e) e) (n 29398 e e)))
       (n 29489
        (n 29468 (n 29464 (n 29424 e e) e) (n 29482 e e))
        (n 29497 (n 29493 (n 29491 e e) e) (n 29534 e e))))
      (n 29679
       (n 29629
        (n 29596 (n 29592 (n 29578 e e) e) (n 29598 e e))
        (n 29673 (n 29648 (n 29646 e e) e) (n 29675 e e)))
       (n 29692
        (n 29686 (n 29684 (n 29681 e e) e) (n 29691 e e))
        (n 29849 (n 29697 (n 29695 e e) e) (n 29851 e e)))))))
   (n 38637
    (n 35957
     (n 34647
      (n 31913
       (n 29894
        (n 29873 (n 29872 (n 29861 e e) e) (n 29893 (n 29892 e e) e))
        (n 31821 (n 31812 (n 29895 e e) e) (n 31912 e e)))
       (n 32923
        (n 32737 (n 31931 (n 31921 e e) e) (n 32747 e e))
        (n 34393 (n 32967 (n 32957 e e) e) (n 34394 e e))))
      (n 34965
       (n 34858
        (n 34696 (n 34695 (n 34684 e e) e) (n 34838 e e))
        (n 34939 (n 34934 (n 34864 e e) e) (n 34947 e e)))
       (n 35737
        (n 35395 (n 34974 (n 34969 e e) e) (n 35694 e e))
        (n 35935 (n 35924 (n 35747 e e) e) (n 35939 e e)))))
     (n 37683
      (n 37357
       (n 36837
        (n 36496 (n 35969 (n 35964 e e) e) (n 36593 e e))
        (n 37274 (n 37273 (n 37247 e e) e) (n 37278 e e)))
       (n 37573
        (n 37397 (n 37383 (n 37368 e e) e) (n 37537 e e))
        (n 37672 (n 37585 (n 37574 e e) e) (n 37681 e e))))
      (n 38283
       (n 37937
        (n 37872 (n 37861 (n 37692 e e) e) (n 37892 e e))
        (n 37974 (n 37973 (n 37947 e e) e) (n 38256 e e)))
       (n 38378
        (n 38367 (n 38289 (n 38287 e e) e) (n 38373 e e))
        (n 38483 (n 38398 (n 38393 e e) e) (n 38485 e e))))))
    (n 39536
     (n 39298
      (n 38982
       (n 38782
        (n 38685 (n 38681 (n 38673 e e) e) (n 38696 (n 38691 e e) e))
        (n 38961 (n 38791 (n 38783 e e) e) (n 38971 e e)))
       (n 39197
        (n 39195 (n 39131 (n 38983 e e) e) (n 39196 e e))
        (n 39293 (n 39267 (n 39254 e e) e) (n 39294 e e))))
      (n 39465
       (n 39376
        (n 39356 (n 39349 (n 39343 e e) e) (n 39359 e e))
        (n 39434 (n 39389 (n 39383 e e) e) (n 39439 e e)))
       (n 39493
        (n 39478 (n 39474 (n 39469 e e) e) (n 39492 e e))
        (n 39524 (n 39498 (n 39496 e e) e) (n 39535 e e)))))
     (n 39894
      (n 39737
       (n 39585
        (n 39564 (n 39563 (n 39539 e e) e) (n 39569 e e))
        (n 39596 (n 39593 (n 39591 e e) e) (n 39597 e e)))
       (n 39796
        (n 39791 (n 39784 (n 39747 e e) e) (n 39795 e e))
        (n 39892 (n 39872 (n 39861 e e) e) (n 39893 e e))))
      (n 42498
       (n 41934
        (n 41925 (n 41921 (n 41912 e e) e) (n 41929 e e))
        (n 42492 (n 42478 (n 41979 e e) e) (n 42496 e e)))
       (n 42597
        (n 42593 (n 42591 (n 42528 e e) e) (n 42595 e e))
        (n 42728 (n 42726 (n 42724 e e) e) (n 42731 e e))))))))

def B5ll : Tree :=
  n 23929 B5lll B5llr

def B5lrl : Tree :=
  (n 47938
   (n 45794
    (n 43952
     (n 43497
      (n 42951
       (n 42928
        (n 42747 (n 42739 (n 42737 e e) e) (n 42924 (n 42748 e e) e))
        (n 42948 (n 42946 (n 42942 e e) e) (n 42949 e e)))
       (n 43468
        (n 42959 (n 42957 (n 42953 e e) e) (n 42968 e e))
        (n 43491 (n 43486 (n 43482 e e) e) (n 43493 e e))))
      (n 43846
       (n 43648
        (n 43596 (n 43592 (n 43578 e e) e) (n 43598 e e))
        (n 43837 (n 43831 (n 43828 e e) e) (n 43839 e e)))
       (n 43938
        (n 43914 (n 43868 (n 43848 e e) e) (n 43934 e e))
        (n 43947 (n 43943 (n 43941 e e) e) (n 43949 e e)))))
     (n 45464
      (n 45293
       (n 45251
        (n 43959 (n 43958 (n 43956 e e) e) (n 43978 e e))
        (n 45282 (n 45262 (n 45259 e e) e) (n 45291 e e)))
       (n 45372
        (n 45354 (n 45295 (n 45294 e e) e) (n 45356 e e))
        (n 45392 (n 45378 (n 45376 e e) e) (n 45398 e e))))
      (n 45737
       (n 45482
        (n 45475 (n 45471 (n 45468 e e) e) (n 45479 e e))
        (n 45691 (n 45686 (n 45486 e e) e) (n 45697 e e)))
       (n 45749
        (n 45745 (n 45741 (n 45738 e e) e) (n 45747 e e))
        (n 45758 (n 45756 (n 45754 e e) e) (n 45759 e e))))))
    (n 46942
     (n 46564
      (n 45868
       (n 45848
        (n 45798 (n 45796 (n 45795 e e) e) (n 45846 (n 45828 e e) e))
        (n 45859 (n 45857 (n 45851 e e) e) (n 45864 e e)))
       (n 46474
        (n 46454 (n 46438 (n 46348 e e) e) (n 46458 e e))
        (n 46496 (n 46492 (n 46478 e e) e) (n 46498 e e))))
      (n 46845
       (n 46764
        (n 46593 (n 46591 (n 46568 e e) e) (n 46597 e e))
        (n 46841 (n 46838 (n 46768 e e) e) (n 46843 e e)))
       (n 46874
        (n 46854 (n 46849 (n 46847 e e) e) (n 46858 e e))
        (n 46898 (n 46894 (n 46878 e e) e) (n 46928 e e)))))
     (n 47493
      (n 46984
       (n 46953
        (n 46949 (n 46948 (n 46946 e e) e) (n 46951 e e))
        (n 46964 (n 46959 (n 46957 e e) e) (n 46968 e e)))
       (n 47464
        (n 47274 (n 47273 (n 47247 e e) e) (n 47427 e e))
        (n 47486 (n 47482 (n 47468 e e) e) (n 47491 e e))))
      (n 47596
       (n 47573
        (n 47537 (n 47497 (n 47494 e e) e) (n 47545 e e))
        (n 47592 (n 47578 (n 47574 e e) e) (n 47595 e e)))
       (n 47864
        (n 47675 (n 47629 (n 47598 e e) e) (n 47679 e e))
        (n 47879 (n 47875 (n 47868 e e) e) (n 47937 e e)))))))
   (n 49349
    (n 48652
     (n 48342
      (n 47978
       (n 47956
        (n 47947 (n 47943 (n 47941 e e) e) (n 47952 (n 47949 e e) e))
        (n 47973 (n 47959 (n 47958 e e) e) (n 47974 e e)))
       (n 48276
        (n 48258 (n 48256 (n 48252 e e) e) (n 48272 e e))
        (n 48296 (n 48292 (n 48278 e e) e) (n 48298 e e))))
      (n 48562
       (n 48384
        (n 48368 (n 48362 (n 48346 e e) e) (n 48382 e e))
        (n 48542 (n 48528 (n 48386 e e) e) (n 48546 e e)))
       (n 48641
        (n 48586 (n 48584 (n 48582 e e) e) (n 48638 e e))
        (n 48647 (n 48645 (n 48643 e e) e) (n 48649 e e)))))
     (n 48986
      (n 48791
       (n 48694
        (n 48676 (n 48672 (n 48656 e e) e) (n 48692 e e))
        (n 48782 (n 48698 (n 48696 e e) e) (n 48786 e e)))
       (n 48968
        (n 48929 (n 48797 (n 48793 e e) e) (n 48964 e e))
        (n 48979 (n 48975 (n 48971 e e) e) (n 48982 e e))))
      (n 49259
       (n 49197
        (n 49192 (n 49179 (n 49129 e e) e) (n 49196 e e))
        (n 49251 (n 49249 (n 49219 e e) e) (n 49254 e e)))
       (n 49291
        (n 49282 (n 49267 (n 49262 e e) e) (n 49289 e e))
        (n 49295 (n 49294 (n 49293 e e) e) (n 49343 e e))))))
    (n 49758
     (n 49646
      (n 49439
       (n 49392
        (n 49372 (n 49359 (n 49356 e e) e) (n 49378 (n 49376 e e) e))
        (n 49398 (n 49395 (n 49394 e e) e) (n 49429 e e)))
       (n 49475
        (n 49471 (n 49469 (n 49468 e e) e) (n 49474 e e))
        (n 49486 (n 49482 (n 49479 e e) e) (n 49627 e e))))
      (n 49695
       (n 49659
        (n 49653 (n 49649 (n 49648 e e) e) (n 49657 e e))
        (n 49691 (n 49686 (n 49684 e e) e) (n 49694 e e)))
       (n 49745
        (n 49738 (n 49737 (n 49697 e e) e) (n 49741 e e))
        (n 49754 (n 49749 (n 49747 e e) e) (n 49756 e e)))))
     (n 52679
      (n 49892
       (n 49798
        (n 49795 (n 49794 (n 49759 e e) e) (n 49796 e e))
        (n 49868 (n 49864 (n 49829 e e) e) (n 49879 e e)))
       (n 51929
        (n 51759 (n 49897 (n 49893 e e) e) (n 51856 e e))
        (n 52595 (n 51979 (n 51965 e e) e) (n 52629 e e))))
      (n 52959
       (n 52914
        (n 52836 (n 52831 (n 52825 e e) e) (n 52879 e e))
        (n 52941 (n 52937 (n 52919 e e) e) (n 52949 e e)))
       (n 53593
        (n 53545 (n 53496 (n 52989 e e) e) (n 53565 e e))
        (n 53724 (n 53676 (n 53656 e e) e) (n 53739 e e))))))))

def B5lrr : Tree :=
  (n 59539
   (n 57494
    (n 56465
     (n 54684
      (n 53985
       (n 53941
        (n 53931 (n 53926 (n 53786 e e) e) (n 53937 (n 53935 e e) e))
        (n 53953 (n 53949 (n 53946 e e) e) (n 53959 e e)))
       (n 54535
        (n 54391 (n 54259 (n 53986 e e) e) (n 54529 e e))
        (n 54579 (n 54575 (n 54574 e e) e) (n 54645 e e))))
      (n 54864
       (n 54759
        (n 54749 (n 54698 (n 54689 e e) e) (n 54754 e e))
        (n 54838 (n 54795 (n 54794 e e) e) (n 54858 e e)))
       (n 56361
        (n 56316 (n 56261 (n 54869 e e) e) (n 56356 e e))
        (n 56376 (n 56367 (n 56365 e e) e) (n 56378 e e)))))
     (n 56867
      (n 56586
       (n 56535
        (n 56493 (n 56489 (n 56467 e e) e) (n 56498 e e))
        (n 56581 (n 56575 (n 56536 e e) e) (n 56585 e e)))
       (n 56797
        (n 56736 (n 56596 (n 56591 e e) e) (n 56796 e e))
        (n 56856 (n 56851 (n 56849 e e) e) (n 56865 e e))))
      (n 56967
       (n 56951
        (n 56943 (n 56916 (n 56915 e e) e) (n 56949 e e))
        (n 56961 (n 56959 (n 56956 e e) e) (n 56965 e e)))
       (n 57379
        (n 57329 (n 57159 (n 56976 e e) e) (n 57375 e e))
        (n 57472 (n 57454 (n 57386 e e) e) (n 57478 e e))))))
    (n 58683
     (n 57949
      (n 57675
       (n 57587
        (n 57545 (n 57519 (n 57498 e e) e) (n 57582 (n 57565 e e) e))
        (n 57629 (n 57595 (n 57591 e e) e) (n 57674 e e)))
       (n 57836
        (n 57697 (n 57692 (n 57679 e e) e) (n 57829 e e))
        (n 57879 (n 57875 (n 57874 e e) e) (n 57919 e e))))
      (n 58483
       (n 57984
        (n 57962 (n 57959 (n 57951 e e) e) (n 57967 e e))
        (n 58285 (n 58281 (n 57989 e e) e) (n 58469 e e)))
       (n 58593
        (n 58573 (n 58565 (n 58485 e e) e) (n 58578 e e))
        (n 58649 (n 58598 (n 58595 e e) e) (n 58656 e e)))))
     (n 59254
      (n 58979
       (n 58785
        (n 58735 (n 58689 (n 58687 e e) e) (n 58736 e e))
        (n 58929 (n 58797 (n 58786 e e) e) (n 58935 e e)))
       (n 59192
        (n 59129 (n 58986 (n 58985 e e) e) (n 59179 e e))
        (n 59237 (n 59197 (n 59193 e e) e) (n 59249 e e))))
      (n 59353
       (n 59296
        (n 59294 (n 59259 (n 59258 e e) e) (n 59295 e e))
        (n 59346 (n 59327 (n 59298 e e) e) (n 59349 e e)))
       (n 59395
        (n 59391 (n 59386 (n 59359 e e) e) (n 59394 e e))
        (n 59525 (n 59524 (n 59397 e e) e) (n 59529 e e)))))))
   (n 64346
    (n 61367
     (n 59751
      (n 59659
       (n 59582
        (n 59574 (n 59571 (n 59569 e e) e) (n 59579 (n 59575 e e) e))
        (n 59649 (n 59643 (n 59585 e e) e) (n 59656 e e)))
       (n 59695
        (n 59692 (n 59676 (n 59672 e e) e) (n 59694 e e))
        (n 59745 (n 59719 (n 59698 e e) e) (n 59749 e e))))
      (n 59794
       (n 59782
        (n 59762 (n 59759 (n 59754 e e) e) (n 59767 e e))
        (n 59791 (n 59789 (n 59787 e e) e) (n 59793 e e)))
       (n 59892
        (n 59836 (n 59829 (n 59795 e e) e) (n 59879 e e))
        (n 61361 (n 59897 (n 59896 e e) e) (n 61365 e e)))))
     (n 63565
      (n 62724
       (n 61916
        (n 61471 (n 61378 (n 61376 e e) e) (n 61851 e e))
        (n 61965 (n 61961 (n 61956 e e) e) (n 61967 e e)))
       (n 62946
        (n 62935 (n 62931 (n 62926 e e) e) (n 62937 e e))
        (n 63491 (n 63436 (n 63161 e e) e) (n 63496 e e))))
      (n 63787
       (n 63676
        (n 63598 (n 63593 (n 63567 e e) e) (n 63656 e e))
        (n 63767 (n 63765 (n 63739 e e) e) (n 63785 e e)))
       (n 63875
        (n 63836 (n 63831 (n 63825 e e) e) (n 63848 e e))
        (n 63897 (n 63896 (n 63895 e e) e) (n 64171 e e))))))
    (n 65251
     (n 64854
      (n 64678
       (n 64546
        (n 64391 (n 64384 (n 64348 e e) e) (n 64397 (n 64395 e e) e))
        (n 64656 (n 64584 (n 64548 e e) e) (n 64676 e e)))
       (n 64767
        (n 64698 (n 64694 (n 64692 e e) e) (n 64748 e e))
        (n 64838 (n 64834 (n 64787 e e) e) (n 64852 e e))))
      (n 64935
       (n 64898
        (n 64878 (n 64876 (n 64858 e e) e) (n 64896 e e))
        (n 64928 (n 64926 (n 64924 e e) e) (n 64931 e e)))
       (n 64962
        (n 64942 (n 64939 (n 64937 e e) e) (n 64948 e e))
        (n 64969 (n 64968 (n 64964 e e) e) (n 64986 e e)))))
     (n 65646
      (n 65372
       (n 65354
        (n 65283 (n 65282 (n 65259 e e) e) (n 65284 e e))
        (n 65365 (n 65361 (n 65356 e e) e) (n 65367 e e)))
       (n 65398
        (n 65393 (n 65392 (n 65378 e e) e) (n 65394 e e))
        (n 65636 (n 65635 (n 65631 e e) e) (n 65637 e e))))
      (n 65756
       (n 65691
        (n 65685 (n 65684 (n 65648 e e) e) (n 65686 e e))
        (n 65697 (n 65696 (n 65695 e e) e) (n 65754 e e)))
       (n 65851
        (n 65815 (n 65798 (n 65794 e e) e) (n 65848 e e))
        (n 65865 (n 65859 (n 65856 e e) e) (n 65916 e e))))))))

def B5lr : Tree :=
  n 53785 B5lrl B5lrr

def B5l : Tree :=
  n 42735 B5ll B5lr

def B5rll : Tree :=
  (n 69897
   (n 68582
    (n 67631
     (n 67367
      (n 65976
       (n 65961
        (n 65939 (n 65938 (n 65934 e e) e) (n 65958 (n 65952 e e) e))
        (n 65969 (n 65967 (n 65965 e e) e) (n 65974 e e)))
       (n 67317
        (n 67284 (n 67271 (n 65978 e e) e) (n 67316 e e))
        (n 67361 (n 67354 (n 67318 e e) e) (n 67365 e e))))
      (n 67398
       (n 67387
        (n 67378 (n 67376 (n 67371 e e) e) (n 67381 e e))
        (n 67393 (n 67392 (n 67389 e e) e) (n 67394 e e)))
       (n 67478
        (n 67471 (n 67467 (n 67417 e e) e) (n 67476 e e))
        (n 67578 (n 67576 (n 67487 e e) e) (n 67598 e e)))))
     (n 67967
      (n 67696
       (n 67648
        (n 67637 (n 67636 (n 67635 e e) e) (n 67647 (n 67646 e e) e))
        (n 67691 (n 67686 (n 67684 e e) e) (n 67695 e e)))
       (n 67847
        (n 67837 (n 67831 (n 67697 e e) e) (n 67846 e e))
        (n 67961 (n 67956 (n 67848 e e) e) (n 67965 e e))))
      (n 68395
       (n 68379
        (n 68151 (n 67978 (n 67976 e e) e) (n 68375 e e))
        (n 68386 (n 68384 (n 68381 e e) e) (n 68391 e e)))
       (n 68478
        (n 68454 (n 68434 (n 68397 e e) e) (n 68474 e e))
        (n 68498 (n 68496 (n 68494 e e) e) (n 68565 e e))))))
    (n 69468
     (n 68946
      (n 68735
       (n 68676
        (n 68589 (n 68587 (n 68584 e e) e) (n 68656 (n 68654 e e) e))
        (n 68698 (n 68694 (n 68692 e e) e) (n 68731 e e)))
       (n 68785
        (n 68748 (n 68747 (n 68737 e e) e) (n 68784 e e))
        (n 68935 (n 68931 (n 68786 e e) e) (n 68937 e e))))
      (n 69284
       (n 69161
        (n 68985 (n 68984 (n 68948 e e) e) (n 68986 e e))
        (n 69194 (n 69193 (n 69192 e e) e) (n 69237 e e)))
       (n 69435
        (n 69296 (n 69295 (n 69291 e e) e) (n 69424 e e))
        (n 69463 (n 69439 (n 69436 e e) e) (n 69464 e e)))))
     (n 69649
      (n 69567
       (n 69496
        (n 69491 (n 69486 (n 69469 e e) e) (n 69493 e e))
        (n 69539 (n 69534 (n 69497 e e) e) (n 69565 e e)))
       (n 69593
        (n 69578 (n 69574 (n 69569 e e) e) (n 69592 e e))
        (n 69643 (n 69598 (n 69596 e e) e) (n 69648 e e))))
      (n 69793
       (n 69684
        (n 69676 (n 69659 (n 69656 e e) e) (n 69683 e e))
        (n 69765 (n 69754 (n 69689 e e) e) (n 69767 e e)))
       (n 69837
        (n 69831 (n 69798 (n 69794 e e) e) (n 69836 e e))
        (n 69895 (n 69848 (n 69846 e e) e) (n 69896 e e)))))))
   (n 74676
    (n 73683
     (n 71961
      (n 71478
       (n 71389
        (n 71376 (n 71371 (n 71367 e e) e) (n 71387 (n 71378 e e) e))
        (n 71471 (n 71418 (n 71417 e e) e) (n 71476 e e)))
       (n 71581
        (n 71489 (n 71487 (n 71481 e e) e) (n 71498 e e))
        (n 71951 (n 71949 (n 71591 e e) e) (n 71959 e e))))
      (n 73237
       (n 72737
        (n 72627 (n 72474 (n 72395 e e) e) (n 72694 e e))
        (n 72859 (n 72829 (n 72827 e e) e) (n 73171 e e)))
       (n 73573
        (n 73539 (n 73296 (n 73295 e e) e) (n 73547 e e))
        (n 73676 (n 73656 (n 73574 e e) e) (n 73678 e e)))))
     (n 73925
      (n 73787
       (n 73753
        (n 73724 (n 73723 (n 73689 e e) e) (n 73727 e e))
        (n 73768 (n 73767 (n 73754 e e) e) (n 73786 e e)))
       (n 73869
        (n 73834 (n 73794 (n 73793 e e) e) (n 73863 e e))
        (n 73896 (n 73878 (n 73876 e e) e) (n 73898 e e))))
      (n 73979
       (n 73937
        (n 73931 (n 73929 (n 73926 e e) e) (n 73935 e e))
        (n 73973 (n 73947 (n 73946 e e) e) (n 73974 e e)))
       (n 74273
        (n 74181 (n 74171 (n 73986 e e) e) (n 74247 e e))
        (n 74547 (n 74537 (n 74274 e e) e) (n 74643 e e))))))
    (n 75747
     (n 74879
      (n 74786
       (n 74753
        (n 74687 (n 74684 (n 74678 e e) e) (n 74724 (n 74723 e e) e))
        (n 74767 (n 74757 (n 74754 e e) e) (n 74768 e e)))
       (n 74797
        (n 74793 (n 74789 (n 74787 e e) e) (n 74794 e e))
        (n 74876 (n 74867 (n 74864 e e) e) (n 74878 e e))))
      (n 74989
       (n 74937
        (n 74919 (n 74898 (n 74897 e e) e) (n 74934 e e))
        (n 74974 (n 74973 (n 74943 e e) e) (n 74987 e e)))
       (n 75458
        (n 75373 (n 75191 (n 75181 e e) e) (n 75438 e e))
        (n 75694 (n 75658 (n 75657 e e) e) (n 75697 e e)))))
     (n 76261
      (n 75897
       (n 75829
        (n 75787 (n 75769 (n 75767 e e) e) (n 75789 e e))
        (n 75878 (n 75857 (n 75854 e e) e) (n 75879 e e)))
       (n 75953
        (n 75923 (n 75919 (n 75898 e e) e) (n 75924 e e))
        (n 75987 (n 75967 (n 75964 e e) e) (n 75989 e e))))
      (n 76371
       (n 76317
        (n 76294 (n 76293 (n 76272 e e) e) (n 76316 e e))
        (n 76365 (n 76361 (n 76356 e e) e) (n 76367 e e)))
       (n 76465
        (n 76383 (n 76378 (n 76376 e e) e) (n 76389 e e))
        (n 76476 (n 76471 (n 76467 e e) e) (n 76478 e e))))))))

def B5rlr : Tree :=
  (n 79859
   (n 78741
    (n 78371
     (n 76869
      (n 76748
       (n 76737
        (n 76597 (n 76596 (n 76536 e e) e) (n 76736 (n 76731 e e) e))
        (n 76746 (n 76741 (n 76738 e e) e) (n 76747 e e)))
       (n 76797
        (n 76795 (n 76759 (n 76757 e e) e) (n 76796 e e))
        (n 76865 (n 76847 (n 76839 e e) e) (n 76867 e e))))
      (n 76975
       (n 76957
        (n 76929 (n 76923 (n 76916 e e) e) (n 76956 e e))
        (n 76967 (n 76965 (n 76961 e e) e) (n 76968 e e)))
       (n 78283
        (n 78272 (n 76979 (n 76976 e e) e) (n 78281 e e))
        (n 78318 (n 78317 (n 78292 e e) e) (n 78319 e e)))))
     (n 78498
      (n 78418
       (n 78387
        (n 78381 (n 78378 (n 78376 e e) e) (n 78382 e e))
        (n 78398 (n 78391 (n 78389 e e) e) (n 78417 e e)))
       (n 78478
        (n 78471 (n 78467 (n 78419 e e) e) (n 78476 e e))
        (n 78489 (n 78487 (n 78481 e e) e) (n 78491 e e))))
      (n 78597
       (n 78579
        (n 78575 (n 78529 (n 78518 e e) e) (n 78578 e e))
        (n 78587 (n 78586 (n 78581 e e) e) (n 78589 e e)))
       (n 78689
        (n 78685 (n 78647 (n 78598 e e) e) (n 78687 e e))
        (n 78737 (n 78736 (n 78731 e e) e) (n 78738 e e))))))
    (n 79496
     (n 79159
      (n 78938
       (n 78758
        (n 78748 (n 78747 (n 78746 e e) e) (n 78757 (n 78749 e e) e))
        (n 78797 (n 78795 (n 78759 e e) e) (n 78931 e e)))
       (n 78957
        (n 78948 (n 78947 (n 78941 e e) e) (n 78949 e e))
        (n 79149 (n 78959 (n 78958 e e) e) (n 79151 e e))))
      (n 79381
       (n 79195
        (n 79193 (n 79192 (n 79161 e e) e) (n 79194 e e))
        (n 79373 (n 79346 (n 79329 e e) e) (n 79379 e e)))
       (n 79397
        (n 79392 (n 79391 (n 79386 e e) e) (n 79395 e e))
        (n 79478 (n 79474 (n 79434 e e) e) (n 79492 e e)))))
     (n 79694
      (n 79593
       (n 79567
        (n 79524 (n 79519 (n 79498 e e) e) (n 79564 e e))
        (n 79589 (n 79587 (n 79582 e e) e) (n 79591 e e)))
       (n 79657
        (n 79654 (n 79629 (n 79597 e e) e) (n 79656 e e))
        (n 79679 (n 79676 (n 79675 e e) e) (n 79692 e e))))
      (n 79787
       (n 79765
        (n 79739 (n 79698 (n 79697 e e) e) (n 79747 e e))
        (n 79784 (n 79769 (n 79767 e e) e) (n 79785 e e)))
       (n 79841
        (n 79836 (n 79831 (n 79789 e e) e) (n 79838 e e))
        (n 79857 (n 79849 (n 79847 e e) e) (n 79858 e e)))))))
   (n 84548
    (n 82964
     (n 81518
      (n 81417
       (n 81378
        (n 79896 (n 79895 (n 79894 e e) e) (n 81376 (n 79897 e e) e))
        (n 81389 (n 81387 (n 81381 e e) e) (n 81398 e e)))
       (n 81481
        (n 81471 (n 81419 (n 81418 e e) e) (n 81478 e e))
        (n 81491 (n 81489 (n 81487 e e) e) (n 81498 e e))))
      (n 82724
       (n 81591
        (n 81587 (n 81581 (n 81519 e e) e) (n 81589 e e))
        (n 82524 (n 81691 (n 81598 e e) e) (n 82584 e e)))
       (n 82924
        (n 82838 (n 82834 (n 82728 e e) e) (n 82854 e e))
        (n 82946 (n 82942 (n 82928 e e) e) (n 82948 e e)))))
     (n 83864
      (n 83754
       (n 83458
        (n 83439 (n 83438 (n 83181 e e) e) (n 83457 e e))
        (n 83684 (n 83679 (n 83464 e e) e) (n 83732 e e)))
       (n 83794
        (n 83787 (n 83769 (n 83767 e e) e) (n 83789 e e))
        (n 83845 (n 83843 (n 83828 e e) e) (n 83846 e e))))
      (n 83974
       (n 83919
        (n 83897 (n 83879 (n 83878 e e) e) (n 83898 e e))
        (n 83952 (n 83938 (n 83934 e e) e) (n 83956 e e)))
       (n 84191
        (n 84171 (n 83989 (n 83987 e e) e) (n 84181 e e))
        (n 84364 (n 84348 (n 84346 e e) e) (n 84546 e e))))))
    (n 85295
     (n 84854
      (n 84742
       (n 84678
        (n 84656 (n 84634 (n 84568 e e) e) (n 84676 (n 84658 e e) e))
        (n 84696 (n 84694 (n 84692 e e) e) (n 84724 e e)))
       (n 84787
        (n 84768 (n 84767 (n 84746 e e) e) (n 84786 e e))
        (n 84836 (n 84834 (n 84789 e e) e) (n 84852 e e))))
      (n 84946
       (n 84898
        (n 84878 (n 84876 (n 84856 e e) e) (n 84896 e e))
        (n 84928 (n 84924 (n 84919 e e) e) (n 84942 e e)))
       (n 84989
        (n 84986 (n 84964 (n 84962 e e) e) (n 84987 e e))
        (n 85284 (n 85191 (n 85181 e e) e) (n 85291 e e)))))
     (n 85846
      (n 85657
       (n 85464
        (n 85457 (n 85439 (n 85438 e e) e) (n 85458 e e))
        (n 85648 (n 85469 (n 85468 e e) e) (n 85649 e e)))
       (n 85789
        (n 85758 (n 85754 (n 85659 e e) e) (n 85787 e e))
        (n 85843 (n 85798 (n 85794 e e) e) (n 85845 e e))))
      (n 85956
       (n 85897
        (n 85878 (n 85868 (n 85864 e e) e) (n 85879 e e))
        (n 85934 (n 85919 (n 85898 e e) e) (n 85952 e e)))
       (n 86191
        (n 85987 (n 85978 (n 85974 e e) e) (n 85989 e e))
        (n 86434 (n 86384 (n 86373 e e) e) (n 86454 e e))))))))

def B5rl : Tree :=
  n 76487 B5rll B5rlr

def B5rrl : Tree :=
  (n 89578
   (n 87581
    (n 87354
     (n 86878
      (n 86739
       (n 86548
        (n 86492 (n 86478 (n 86474 e e) e) (n 86496 (n 86494 e e) e))
        (n 86731 (n 86568 (n 86564 e e) e) (n 86737 e e)))
       (n 86769
        (n 86764 (n 86748 (n 86747 e e) e) (n 86768 e e))
        (n 86858 (n 86854 (n 86834 e e) e) (n 86874 e e))))
      (n 86984
       (n 86942
        (n 86919 (n 86898 (n 86894 e e) e) (n 86924 e e))
        (n 86967 (n 86964 (n 86946 e e) e) (n 86968 e e)))
       (n 87282
        (n 87271 (n 87262 (n 86989 e e) e) (n 87273 e e))
        (n 87317 (n 87316 (n 87284 e e) e) (n 87318 e e)))))
     (n 87467
      (n 87383
       (n 87371
        (n 87365 (n 87361 (n 87356 e e) e) (n 87367 e e))
        (n 87378 (n 87376 (n 87372 e e) e) (n 87381 e e)))
       (n 87417
        (n 87392 (n 87389 (n 87387 e e) e) (n 87394 e e))
        (n 87424 (n 87419 (n 87418 e e) e) (n 87464 e e))))
      (n 87487
       (n 87478
        (n 87475 (n 87471 (n 87468 e e) e) (n 87476 e e))
        (n 87482 (n 87481 (n 87479 e e) e) (n 87486 e e)))
       (n 87498
        (n 87493 (n 87491 (n 87489 e e) e) (n 87497 e e))
        (n 87576 (n 87574 (n 87534 e e) e) (n 87578 e e))))))
    (n 89295
     (n 87851
      (n 87648
       (n 87598
        (n 87589 (n 87587 (n 87585 e e) e) (n 87596 (n 87592 e e) e))
        (n 87646 (n 87637 (n 87631 e e) e) (n 87647 e e)))
       (n 87841
        (n 87838 (n 87837 (n 87831 e e) e) (n 87839 e e))
        (n 87848 (n 87847 (n 87846 e e) e) (n 87849 e e))))
      (n 87974
       (n 87868
        (n 87859 (n 87858 (n 87857 e e) e) (n 87864 e e))
        (n 87956 (n 87952 (n 87934 e e) e) (n 87958 e e)))
       (n 89262
        (n 89251 (n 87978 (n 87976 e e) e) (n 89259 e e))
        (n 89291 (n 89284 (n 89282 e e) e) (n 89293 e e)))))
     (n 89465
      (n 89389
       (n 89372
        (n 89354 (n 89319 (n 89318 e e) e) (n 89356 e e))
        (n 89383 (n 89381 (n 89376 e e) e) (n 89387 e e)))
       (n 89417
        (n 89394 (n 89392 (n 89391 e e) e) (n 89398 e e))
        (n 89424 (n 89419 (n 89418 e e) e) (n 89464 e e))))
      (n 89491
       (n 89481
        (n 89478 (n 89475 (n 89471 e e) e) (n 89479 e e))
        (n 89487 (n 89486 (n 89482 e e) e) (n 89489 e e)))
       (n 89519
        (n 89498 (n 89497 (n 89493 e e) e) (n 89518 e e))
        (n 89574 (n 89536 (n 89534 e e) e) (n 89576 e e)))))))
   (n 91949
    (n 91294
     (n 89758
      (n 89646
       (n 89592
        (n 89587 (n 89585 (n 89581 e e) e) (n 89591 (n 89589 e e) e))
        (n 89619 (n 89598 (n 89596 e e) e) (n 89645 e e)))
       (n 89695
        (n 89689 (n 89686 (n 89684 e e) e) (n 89691 e e))
        (n 89754 (n 89698 (n 89697 e e) e) (n 89756 e e))))
      (n 89847
       (n 89837
        (n 89798 (n 89796 (n 89794 e e) e) (n 89831 e e))
        (n 89841 (n 89839 (n 89838 e e) e) (n 89846 e e)))
       (n 89858
        (n 89851 (n 89849 (n 89848 e e) e) (n 89857 e e))
        (n 89868 (n 89864 (n 89859 e e) e) (n 89869 e e)))))
     (n 91581
      (n 91487
       (n 91398
        (n 91389 (n 91387 (n 91319 e e) e) (n 91391 e e))
        (n 91478 (n 91419 (n 91418 e e) e) (n 91481 e e)))
       (n 91518
        (n 91492 (n 91491 (n 91489 e e) e) (n 91498 e e))
        (n 91575 (n 91529 (n 91519 e e) e) (n 91579 e e))))
      (n 91759
       (n 91619
        (n 91597 (n 91591 (n 91589 e e) e) (n 91598 e e))
        (n 91698 (n 91691 (n 91689 e e) e) (n 91749 e e)))
       (n 91938
        (n 91929 (n 91925 (n 91795 e e) e) (n 91931 e e))
        (n 91947 (n 91941 (n 91939 e e) e) (n 91948 e e))))))
    (n 92914
     (n 92545
      (n 92159
       (n 91968
        (n 91958 (n 91957 (n 91951 e e) e) (n 91961 (n 91959 e e) e))
        (n 91979 (n 91975 (n 91969 e e) e) (n 92149 e e)))
       (n 92379
        (n 92329 (n 92195 (n 92194 e e) e) (n 92375 e e))
        (n 92494 (n 92397 (n 92392 e e) e) (n 92519 e e))))
      (n 92697
       (n 92629
        (n 92595 (n 92589 (n 92587 e e) e) (n 92625 e e))
        (n 92679 (n 92675 (n 92674 e e) e) (n 92692 e e)))
       (n 92859
        (n 92849 (n 92829 (n 92827 e e) e) (n 92857 e e))
        (n 92894 (n 92879 (n 92875 e e) e) (n 92895 e e)))))
     (n 93469
      (n 92967
       (n 92939
        (n 92932 (n 92919 (n 92915 e e) e) (n 92937 e e))
        (n 92959 (n 92949 (n 92941 e e) e) (n 92962 e e)))
       (n 93191
        (n 92985 (n 92984 (n 92969 e e) e) (n 92989 e e))
        (n 93439 (n 93438 (n 93292 e e) e) (n 93458 e e))))
      (n 93724
       (n 93539
        (n 93496 (n 93494 (n 93493 e e) e) (n 93537 e e))
        (n 93595 (n 93593 (n 93569 e e) e) (n 93596 e e)))
       (n 93769
        (n 93739 (n 93736 (n 93735 e e) e) (n 93768 e e))
        (n 93839 (n 93834 (n 93797 e e) e) (n 93867 e e))))))))

def B5rrr : Tree :=
  (n 96768
   (n 95254
    (n 94787
     (n 94294
      (n 93979
       (n 93946
        (n 93919 (n 93898 (n 93878 e e) e) (n 93943 (n 93929 e e) e))
        (n 93956 (n 93953 (n 93949 e e) e) (n 93959 e e)))
       (n 94191
        (n 94179 (n 94129 (n 93989 e e) e) (n 94181 e e))
        (n 94249 (n 94197 (n 94192 e e) e) (n 94259 e e))))
      (n 94684
       (n 94394
        (n 94359 (n 94349 (n 94295 e e) e) (n 94393 e e))
        (n 94658 (n 94649 (n 94395 e e) e) (n 94659 e e)))
       (n 94719
        (n 94695 (n 94694 (n 94685 e e) e) (n 94696 e e))
        (n 94754 (n 94749 (n 94745 e e) e) (n 94759 e e)))))
     (n 94935
      (n 94897
       (n 94864
        (n 94795 (n 94794 (n 94789 e e) e) (n 94829 e e))
        (n 94879 (n 94878 (n 94865 e e) e) (n 94892 e e)))
       (n 94921
        (n 94917 (n 94912 (n 94898 e e) e) (n 94919 e e))
        (n 94929 (n 94925 (n 94924 e e) e) (n 94934 e e))))
      (n 94989
       (n 94974
        (n 94965 (n 94964 (n 94939 e e) e) (n 94969 e e))
        (n 94982 (n 94979 (n 94975 e e) e) (n 94987 e e)))
       (n 95191
        (n 95179 (n 95175 (n 95129 e e) e) (n 95181 e e))
        (n 95245 (n 95197 (n 95192 e e) e) (n 95249 e e))))))
    (n 95879
     (n 95719
      (n 95395
       (n 95349
        (n 95294 (n 95259 (n 95256 e e) e) (n 95298 (n 95295 e e) e))
        (n 95393 (n 95359 (n 95351 e e) e) (n 95394 e e)))
       (n 95659
        (n 95652 (n 95649 (n 95641 e e) e) (n 95658 e e))
        (n 95696 (n 95695 (n 95694 e e) e) (n 95715 e e))))
      (n 95789
       (n 95759
        (n 95751 (n 95749 (n 95745 e e) e) (n 95754 e e))
        (n 95782 (n 95767 (n 95762 e e) e) (n 95787 e e)))
       (n 95829
        (n 95795 (n 95794 (n 95791 e e) e) (n 95827 e e))
        (n 95872 (n 95856 (n 95854 e e) e) (n 95878 e e)))))
     (n 95982
      (n 95934
       (n 95917
        (n 95898 (n 95897 (n 95892 e e) e) (n 95912 e e))
        (n 95925 (n 95924 (n 95919 e e) e) (n 95929 e e)))
       (n 95969
        (n 95964 (n 95939 (n 95935 e e) e) (n 95965 e e))
        (n 95975 (n 95974 (n 95971 e e) e) (n 95979 e e))))
      (n 96494
       (n 96439
        (n 96191 (n 95989 (n 95987 e e) e) (n 96292 e e))
        (n 96485 (n 96469 (n 96458 e e) e) (n 96493 e e)))
       (n 96595
        (n 96569 (n 96539 (n 96496 e e) e) (n 96593 e e))
        (n 96739 (n 96738 (n 96596 e e) e) (n 96757 e e)))))))
   (n 98272
    (n 97595
     (n 97194
      (n 96943
       (n 96867
        (n 96837 (n 96797 (n 96769 e e) e) (n 96845 (n 96839 e e) e))
        (n 96919 (n 96898 (n 96869 e e) e) (n 96929 e e)))
       (n 96959
        (n 96953 (n 96949 (n 96946 e e) e) (n 96956 e e))
        (n 97149 (n 96989 (n 96979 e e) e) (n 97159 e e))))
      (n 97472
       (n 97381
        (n 97375 (n 97329 (n 97195 e e) e) (n 97379 e e))
        (n 97397 (n 97392 (n 97386 e e) e) (n 97454 e e)))
       (n 97545
        (n 97498 (n 97494 (n 97478 e e) e) (n 97519 e e))
        (n 97589 (n 97587 (n 97582 e e) e) (n 97591 e e)))))
     (n 97874
      (n 97829
       (n 97675
        (n 97638 (n 97629 (n 97625 e e) e) (n 97674 e e))
        (n 97697 (n 97692 (n 97679 e e) e) (n 97825 e e)))
       (n 97849
        (n 97841 (n 97838 (n 97831 e e) e) (n 97847 e e))
        (n 97858 (n 97857 (n 97852 e e) e) (n 97859 e e))))
      (n 97939
       (n 97914
        (n 97894 (n 97879 (n 97875 e e) e) (n 97895 e e))
        (n 97932 (n 97919 (n 97915 e e) e) (n 97937 e e)))
       (n 97967
        (n 97959 (n 97951 (n 97949 e e) e) (n 97962 e e))
        (n 97985 (n 97984 (n 97969 e e) e) (n 97989 e e))))))
    (n 98597
     (n 98419
      (n 98378
       (n 98318
        (n 98292 (n 98283 (n 98281 e e) e) (n 98317 (n 98294 e e) e))
        (n 98371 (n 98367 (n 98319 e e) e) (n 98376 e e)))
       (n 98391
        (n 98387 (n 98382 (n 98381 e e) e) (n 98389 e e))
        (n 98417 (n 98398 (n 98393 e e) e) (n 98418 e e))))
      (n 98518
       (n 98487
        (n 98478 (n 98471 (n 98465 e e) e) (n 98481 e e))
        (n 98492 (n 98491 (n 98489 e e) e) (n 98498 e e)))
       (n 98581
        (n 98578 (n 98529 (n 98519 e e) e) (n 98579 e e))
        (n 98589 (n 98587 (n 98586 e e) e) (n 98591 e e)))))
     (n 98795
      (n 98698
       (n 98685
        (n 98637 (n 98619 (n 98598 e e) e) (n 98645 e e))
        (n 98691 (n 98689 (n 98687 e e) e) (n 98696 e e)))
       (n 98748
        (n 98741 (n 98738 (n 98731 e e) e) (n 98747 e e))
        (n 98758 (n 98757 (n 98749 e e) e) (n 98759 e e))))
      (n 98949
       (n 98938
        (n 98929 (n 98925 (n 98797 e e) e) (n 98931 e e))
        (n 98947 (n 98941 (n 98939 e e) e) (n 98948 e e)))
       (n 98961
        (n 98958 (n 98957 (n 98951 e e) e) (n 98959 e e))
        (n 98975 (n 98969 (n 98968 e e) e) (n 98979 e e))))))))

def B5rr : Tree :=
  n 93869 B5rrl B5rrr

def B5r : Tree :=
  n 86458 B5rl B5rr

def B5 : Tree :=
  n 65932 B5l B5r

def B6ll : Tree :=
  (n 196919
   (n 181581
    (n 169192
     (n 149197
      (n 138982
       (n 138256 (n 131912 (n 129131 e e) (n 131921 e e)) (n 138791 (n 138782 e e) (n 138971 e e)))
       (n 139376 (n 139197 (n 139196 e e) (n 139356 e e)) (n 139893 (n 139892 e e) e)))
      (n 159192
       (n 149892 (n 149294 (n 149254 e e) (n 149359 e e)) (n 158786 (n 158656 e e) (n 158986 e e)))
       (n 159897 (n 159754 (n 159659 e e) (n 159794 e e)) (n 163676 (n 163656 e e) e))))
     (n 174678
      (n 171376
       (n 169767 (n 169656 (n 169193 e e) (n 169676 e e)) (n 169896 (n 169836 e e) (n 169897 e e)))
       (n 173787 (n 171471 (n 171378 e e) (n 173767 e e)) (n 174676 (n 174171 e e) e)))
      (n 181389
       (n 174878 (n 174787 (n 174767 e e) (n 174876 e e)) (n 179831 (n 174898 e e) (n 181387 e e)))
       (n 181487 (n 181478 (n 181418 e e) (n 181481 e e)) (n 181498 (n 181489 e e) e)))))
    (n 191581
     (n 185789
      (n 184898
       (n 184181 (n 183878 (n 181591 e e) (n 183898 e e)) (n 184789 (n 184787 e e) (n 184878 e e)))
       (n 185181 (n 184987 (n 184919 e e) (n 184989 e e)) (n 185787 (n 185191 e e) e)))
      (n 191398
       (n 185898 (n 185879 (n 185878 e e) (n 185897 e e)) (n 185987 (n 185919 e e) (n 185989 e e)))
       (n 191498 (n 191489 (n 191419 e e) (n 191491 e e)) (n 191519 (n 191518 e e) e))))
     (n 195181
      (n 194191
       (n 191691 (n 191591 (n 191589 e e) (n 191598 e e)) (n 193956 (n 193919 e e) (n 193989 e e)))
       (n 194924 (n 194898 (n 194878 e e) (n 194919 e e)) (n 194989 (n 194964 e e) e)))
      (n 195934
       (n 195794 (n 195659 (n 195191 e e) (n 195754 e e)) (n 195898 (n 195897 e e) (n 195919 e e)))
       (n 196191 (n 195987 (n 195974 e e) (n 195989 e e)) (n 196898 (n 196768 e e) e))))))
   (n 429493
    (n 359695
     (n 294684
      (n 291949
       (n 219131 (n 196989 (n 196946 e e) (n 197831 e e)) (n 287831 (n 249684 e e) (n 289831 e e)))
       (n 293929 (n 291959 (n 291951 e e) (n 291961 e e)) (n 293979 (n 293946 e e) e)))
      (n 298931
       (n 295964 (n 294974 (n 294934 e e) (n 295924 e e)) (n 296956 (n 296929 e e) (n 296979 e e)))
       (n 349395 (n 298949 (n 298941 e e) (n 298959 e e)) (n 359394 (n 349694 e e) e))))
     (n 394969
      (n 393593
       (n 386967 (n 375747 (n 372737 e e) (n 379747 e e)) (n 392937 (n 391961 e e) (n 393496 e e)))
       (n 394935 (n 394694 (n 394395 e e) (n 394924 e e)) (n 394964 (n 394939 e e) e)))
      (n 395969
       (n 395696 (n 395394 (n 395393 e e) (n 395695 e e)) (n 395939 (n 395934 e e) (n 395965 e e)))
       (n 425978 (n 397967 (n 395974 e e) (n 398931 e e)) (n 429491 (n 427378 e e) e)))))
    (n 469491
     (n 452941
      (n 439478
       (n 429596 (n 429578 (n 429497 e e) (n 429592 e e)) (n 438378 (n 429598 e e) (n 438398 e e)))
       (n 439591 (n 439496 (n 439492 e e) (n 439498 e e)) (n 439597 (n 439593 e e) e)))
      (n 458578
       (n 457591 (n 457478 (n 452949 e e) (n 457498 e e)) (n 457951 (n 457595 e e) (n 457959 e e)))
       (n 468478 (n 464748 (n 458598 e e) (n 464968 e e)) (n 469468 (n 468498 e e) e))))
     (n 479593
      (n 472737
       (n 469592 (n 469497 (n 469493 e e) (n 469578 e e)) (n 469598 (n 469596 e e) (n 469648 e e)))
       (n 479496 (n 479478 (n 475747 e e) (n 479492 e e)) (n 479591 (n 479498 e e) e)))
      (n 486492
       (n 483846 (n 479747 (n 479597 e e) (n 483828 e e)) (n 485868 (n 485846 e e) (n 486478 e e)))
       (n 486968 (n 486942 (n 486496 e e) (n 486946 e e)) (n 491979 (n 491929 e e) e)))))))

def B6lr : Tree :=
  (n 659692
   (n 593959
    (n 539376
     (n 496596
      (n 493946
       (n 492949 (n 492937 (n 492679 e e) (n 492941 e e)) (n 493496 (n 492959 e e) (n 493593 e e)))
       (n 494749 (n 493953 (n 493949 e e) (n 493959 e e)) (n 496493 (n 494759 e e) e)))
      (n 497595
       (n 496959 (n 496949 (n 496943 e e) (n 496956 e e)) (n 497498 (n 497478 e e) (n 497591 e e)))
       (n 498929 (n 497951 (n 497949 e e) (n 497959 e e)) (n 539356 (n 498979 e e) e))))
     (n 576759
      (n 565965
       (n 547959 (n 539596 (n 539493 e e) (n 545759 e e)) (n 563676 (n 563656 e e) (n 565856 e e)))
       (n 569656 (n 569565 (n 569496 e e) (n 569593 e e)) (n 575879 (n 569676 e e) e)))
      (n 592949
       (n 579629 (n 576979 (n 576929 e e) (n 578759 e e)) (n 591929 (n 579679 e e) (n 591979 e e)))
       (n 593943 (n 593493 (n 592959 e e) (n 593596 e e)) (n 593956 (n 593949 e e) e)))))
    (n 649392
     (n 597679
      (n 596593
       (n 595759 (n 595749 (n 595259 e e) (n 595754 e e)) (n 595795 (n 595794 e e) (n 596496 e e)))
       (n 596959 (n 596949 (n 596946 e e) (n 596953 e e)) (n 597629 (n 597595 e e) e)))
      (n 638961
       (n 597959 (n 597937 (n 597879 e e) (n 597949 e e)) (n 598979 (n 598929 e e) (n 619676 e e)))
       (n 648584 (n 646946 (n 643956 e e) (n 648384 e e)) (n 649378 (n 649356 e e) e))))
     (n 656365
      (n 649697
       (n 649648 (n 649398 (n 649394 e e) (n 649646 e e)) (n 649691 (n 649684 e e) (n 649695 e e)))
       (n 653937 (n 653931 (n 652831 e e) (n 653935 e e)) (n 656361 (n 653946 e e) e)))
      (n 658565
       (n 656956 (n 656378 (n 656367 e e) (n 656851 e e)) (n 656965 (n 656961 e e) (n 656967 e e)))
       (n 659395 (n 659346 (n 658598 e e) (n 659391 e e)) (n 659656 (n 659397 e e) e))))))
   (n 714787
    (n 687378
     (n 674767
      (n 673876
       (n 673676 (n 659698 (n 659694 e e) (n 673171 e e)) (n 673767 (n 673678 e e) (n 673787 e e)))
       (n 673935 (n 673898 (n 673878 e e) (n 673931 e e)) (n 673986 (n 673937 e e) e)))
      (n 676916
       (n 676367 (n 676361 (n 674787 e e) (n 676365 e e)) (n 676378 (n 676376 e e) (n 676471 e e)))
       (n 678376 (n 676965 (n 676961 e e) (n 676967 e e)) (n 678471 (n 678378 e e) e))))
     (n 694974
      (n 694684
       (n 691931 (n 689376 (n 687851 e e) (n 689851 e e)) (n 694393 (n 692967 e e) (n 694394 e e)))
       (n 694939 (n 694696 (n 694695 e e) (n 694934 e e)) (n 694969 (n 694965 e e) e)))
      (n 696496
       (n 695935 (n 695694 (n 695395 e e) (n 695924 e e)) (n 695964 (n 695939 e e) (n 695969 e e)))
       (n 698378 (n 697937 (n 696593 e e) (n 698367 e e)) (n 714767 (n 698961 e e) e)))))
    (n 767376
     (n 739796
      (n 737937
       (n 737247 (n 714898 (n 714878 e e) (n 735737 e e)) (n 737274 (n 737273 e e) (n 737537 e e)))
       (n 739376 (n 739294 (n 739293 e e) (n 739356 e e)) (n 739795 (n 739737 e e) e)))
      (n 763656
       (n 747947 (n 747573 (n 742737 e e) (n 747574 e e)) (n 747974 (n 747973 e e) (n 749747 e e)))
       (n 763896 (n 763767 (n 763676 e e) (n 763787 e e)) (n 767371 (n 767367 e e) e))))
     (n 783767
      (n 769296
       (n 767471 (n 767387 (n 767378 e e) (n 767417 e e)) (n 767478 (n 767476 e e) (n 767961 e e)))
       (n 769689 (n 769676 (n 769656 e e) (n 769683 e e)) (n 783181 (n 769793 e e) e)))
      (n 783987
       (n 783879 (n 783789 (n 783787 e e) (n 783878 e e)) (n 783898 (n 783897 e e) e))
       (n 784789 (n 784181 (n 783989 e e) (n 784787 e e)) (n 784898 (n 784878 e e) e)))))))

def B6l : Tree :=
  n 492629 B6ll B6lr

def B6rl : Tree :=
  (n 878376
   (n 814898
    (n 791931
     (n 787481
      (n 787387
       (n 787367 (n 785878 (n 784989 e e) (n 785898 e e)) (n 787376 (n 787371 e e) (n 787378 e e)))
       (n 787471 (n 787417 (n 787389 e e) (n 787418 e e)) (n 787478 (n 787476 e e) e)))
      (n 789478
       (n 787581 (n 787489 (n 787487 e e) (n 787498 e e)) (n 789389 (n 789387 e e) (n 789418 e e)))
       (n 789498 (n 789487 (n 789481 e e) (n 789489 e e)) (n 789591 (n 789581 e e) e))))
     (n 797859
      (n 794964
       (n 793929 (n 791949 (n 791941 e e) (n 791959 e e)) (n 793979 (n 793956 e e) (n 794924 e e)))
       (n 796929 (n 795934 (n 795879 e e) (n 795974 e e)) (n 796979 (n 796946 e e) e)))
      (n 798951
       (n 798498 (n 798389 (n 798387 e e) (n 798478 e e)) (n 798591 (n 798581 e e) (n 798949 e e)))
       (n 814787 (n 798961 (n 798959 e e) (n 814181 e e)) (n 814878 (n 814789 e e) e)))))
    (n 873786
     (n 849648
      (n 815989
       (n 815191 (n 814987 (n 814919 e e) (n 814989 e e)) (n 815898 (n 815878 e e) (n 815919 e e)))
       (n 846964 (n 846946 (n 828384 e e) (n 846948 e e)) (n 849468 (n 847464 e e) e)))
      (n 873171
       (n 867691 (n 864964 (n 864948 e e) (n 867378 e e)) (n 869464 (n 868584 e e) (n 869684 e e)))
       (n 873724 (n 873676 (n 873656 e e) (n 873678 e e)) (n 873768 (n 873767 e e) e))))
     (n 874864
      (n 874181
       (n 873878 (n 873834 (n 873787 e e) (n 873876 e e)) (n 873898 (n 873896 e e) (n 873946 e e)))
       (n 874787 (n 874754 (n 874684 e e) (n 874767 e e)) (n 874794 (n 874789 e e) e)))
      (n 874989
       (n 874898 (n 874879 (n 874878 e e) (n 874897 e e)) (n 874974 (n 874934 e e) (n 874987 e e)))
       (n 876376 (n 875924 (n 875854 e e) (n 875964 e e)) (n 876471 (n 876378 e e) e))))))
   (n 898389
    (n 894659
     (n 878498
      (n 878419
       (n 878389 (n 878381 (n 878378 e e) (n 878387 e e)) (n 878417 (n 878398 e e) (n 878418 e e)))
       (n 878487 (n 878478 (n 878471 e e) (n 878481 e e)) (n 878491 (n 878489 e e) e)))
      (n 893878
       (n 878589 (n 878581 (n 878518 e e) (n 878587 e e)) (n 893191 (n 879524 e e) (n 893834 e e)))
       (n 893989 (n 893919 (n 893898 e e) (n 893946 e e)) (n 894191 (n 894181 e e) e))))
     (n 895191
      (n 894897
       (n 894794 (n 894787 (n 894754 e e) (n 894789 e e)) (n 894878 (n 894864 e e) (n 894879 e e)))
       (n 894974 (n 894919 (n 894898 e e) (n 894934 e e)) (n 894989 (n 894987 e e) e)))
      (n 896919
       (n 895919 (n 895856 (n 895854 e e) (n 895898 e e)) (n 895964 (n 895924 e e) (n 895989 e e)))
       (n 898378 (n 896989 (n 896956 e e) (n 898376 e e)) (n 898387 (n 898381 e e) e)))))
    (n 915989
     (n 898587
      (n 898487
       (n 898419 (n 898417 (n 898398 e e) (n 898418 e e)) (n 898478 (n 898471 e e) (n 898481 e e)))
       (n 898518 (n 898491 (n 898489 e e) (n 898498 e e)) (n 898581 (n 898519 e e) e)))
      (n 914878
       (n 898691 (n 898591 (n 898589 e e) (n 898598 e e)) (n 913989 (n 913919 e e) (n 914191 e e)))
       (n 915191 (n 914919 (n 914898 e e) (n 914989 e e)) (n 915919 (n 915898 e e) e))))
     (n 919581
      (n 919419
       (n 919389 (n 916989 (n 916919 e e) (n 919319 e e)) (n 919398 (n 919391 e e) (n 919418 e e)))
       (n 919498 (n 919489 (n 919481 e e) (n 919491 e e)) (n 919519 (n 919518 e e) e)))
      (n 919698
       (n 919619 (n 919591 (n 919589 e e) (n 919598 e e)) (n 919691 (n 919689 e e) e))
       (n 923979 (n 921959 (n 921949 e e) (n 923929 e e)) (n 926759 (n 926294 e e) e)))))))

def B6rr : Tree :=
  (n 959754
   (n 949349
    (n 939496
     (n 929675
      (n 929194
       (n 928949 (n 926975 (n 926929 e e) (n 926979 e e)) (n 929149 (n 928959 e e) (n 929159 e e)))
       (n 929392 (n 929329 (n 929195 e e) (n 929379 e e)) (n 929629 (n 929397 e e) e)))
      (n 934939
       (n 929849 (n 929692 (n 929679 e e) (n 929697 e e)) (n 929894 (n 929859 e e) (n 929895 e e)))
       (n 939439 (n 935939 (n 934969 e e) (n 935969 e e)) (n 939493 (n 939469 e e) e))))
     (n 947595
      (n 942959
       (n 939596 (n 939569 (n 939539 e e) (n 939593 e e)) (n 941979 (n 941929 e e) (n 942949 e e)))
       (n 946949 (n 943959 (n 943949 e e) (n 946849 e e)) (n 947494 (n 946959 e e) e)))
      (n 949192
       (n 948929 (n 947959 (n 947949 e e) (n 948649 e e)) (n 949129 (n 948979 e e) (n 949179 e e)))
       (n 949259 (n 949249 (n 949197 e e) (n 949254 e e)) (n 949295 (n 949294 e e) e)))))
    (n 957545
     (n 949897
      (n 949749
       (n 949649 (n 949394 (n 949359 e e) (n 949395 e e)) (n 949694 (n 949659 e e) (n 949695 e e)))
       (n 949829 (n 949794 (n 949759 e e) (n 949795 e e)) (n 949892 (n 949879 e e) e)))
      (n 953959
       (n 952949 (n 951979 (n 951929 e e) (n 952595 e e)) (n 953941 (n 952959 e e) (n 953949 e e)))
       (n 956951 (n 956591 (n 956498 e e) (n 956949 e e)) (n 957494 (n 956959 e e) e))))
     (n 959197
      (n 957959
       (n 957679 (n 957629 (n 957595 e e) (n 957675 e e)) (n 957879 (n 957875 e e) (n 957949 e e)))
       (n 959129 (n 958929 (n 958797 e e) (n 958979 e e)) (n 959192 (n 959179 e e) e)))
      (n 959395
       (n 959295 (n 959259 (n 959249 e e) (n 959294 e e)) (n 959359 (n 959349 e e) (n 959394 e e)))
       (n 959695 (n 959659 (n 959649 e e) (n 959694 e e)) (n 959749 (n 959745 e e) e))))))
   (n 983181
    (n 976979
     (n 969496
      (n 964939
       (n 959829 (n 959794 (n 959759 e e) (n 959795 e e)) (n 959892 (n 959879 e e) (n 959897 e e)))
       (n 969439 (n 965939 (n 964969 e e) (n 965969 e e)) (n 969493 (n 969469 e e) e)))
      (n 973979
       (n 969596 (n 969569 (n 969539 e e) (n 969593 e e)) (n 971959 (n 971949 e e) (n 973929 e e)))
       (n 976795 (n 976294 (n 975879 e e) (n 976759 e e)) (n 976975 (n 976929 e e) e))))
     (n 979194
      (n 978597
       (n 978498 (n 978389 (n 978387 e e) (n 978478 e e)) (n 978579 (n 978575 e e) (n 978581 e e)))
       (n 978959 (n 978795 (n 978759 e e) (n 978949 e e)) (n 979159 (n 979149 e e) e)))
      (n 979679
       (n 979392 (n 979329 (n 979195 e e) (n 979379 e e)) (n 979629 (n 979397 e e) (n 979675 e e)))
       (n 979859 (n 979697 (n 979692 e e) (n 979849 e e)) (n 979895 (n 979894 e e) e)))))
    (n 987478
     (n 984898
      (n 983987
       (n 983879 (n 983789 (n 983787 e e) (n 983878 e e)) (n 983898 (n 983897 e e) (n 983919 e e)))
       (n 984787 (n 984181 (n 983989 e e) (n 984191 e e)) (n 984878 (n 984789 e e) e)))
      (n 985989
       (n 985191 (n 984987 (n 984919 e e) (n 984989 e e)) (n 985898 (n 985878 e e) (n 985919 e e)))
       (n 987387 (n 986967 (n 986919 e e) (n 986989 e e)) (n 987418 (n 987389 e e) e))))
     (n 989487
      (n 989389
       (n 987498 (n 987487 (n 987481 e e) (n 987489 e e)) (n 989319 (n 987581 e e) (n 989387 e e)))
       (n 989419 (n 989398 (n 989391 e e) (n 989418 e e)) (n 989481 (n 989478 e e) e)))
      (n 989589
       (n 989518 (n 989491 (n 989489 e e) (n 989498 e e)) (n 989581 (n 989519 e e) e))
       (n 989689 (n 989598 (n 989591 e e) (n 989619 e e)) (n 989698 (n 989691 e e) e)))))))

def B6r : Tree :=
  n 926795 B6rl B6rr

def B6 : Tree :=
  n 784987 B6l B6r

def B7 : Tree :=
  (n 9195898
   (n 7874787
    (n 5939593
     (n 3949394
      (n 1915191 (n 1914919 (n 1814898 (n 1814878 e e) e) (n 1914989 e e)) (n 1915919 (n 1915898 e e) (n 1915989 e e)))
      (n 4939596 (n 3959694 (n 3959395 (n 3949695 e e) e) (n 4939493 e e)) (n 4969593 (n 4969496 e e) (n 5939496 e e))))
     (n 6949395
      (n 6496956 (n 5969596 (n 5969493 (n 5957959 e e) e) (n 6493946 e e)) (n 6596946 (n 6593956 e e) (n 6769676 e e)))
      (n 7372737 (n 6959394 (n 6949694 e e) (n 6959695 e e)) (n 7674787 (n 7674767 e e) (n 7874767 e e)))))
    (n 8984878
     (n 8784898
      (n 8784181 (n 7894878 (n 7874898 (n 7874878 e e) e) (n 7894898 e e)) (n 8784789 (n 8784787 e e) (n 8784878 e e)))
      (n 8785898 (n 8784989 (n 8784987 e e) (n 8785878 e e)) (n 8984787 (n 8984181 e e) (n 8984789 e e))))
     (n 8985989
      (n 8985191 (n 8984987 (n 8984919 (n 8984898 e e) e) (n 8984989 e e)) (n 8985898 (n 8985878 e e) (n 8985919 e e)))
      (n 9194898 (n 9193989 (n 9193919 e e) (n 9194191 e e)) (n 9194989 (n 9194919 e e) (n 9195191 e e))))))
   (n 9596949
    (n 9491979
     (n 9296929
      (n 9291949 (n 9196919 (n 9195989 (n 9195919 e e) e) (n 9196989 e e)) (n 9293929 (n 9291959 e e) (n 9293979 e e)))
      (n 9394969 (n 9298959 (n 9298949 (n 9296979 e e) e) (n 9394939 e e)) (n 9395969 (n 9395939 e e) (n 9491929 e e))))
     (n 9498929
      (n 9496949 (n 9493949 (n 9492959 (n 9492949 e e) e) (n 9493959 e e)) (n 9497949 (n 9496959 e e) (n 9497959 e e)))
      (n 9592949 (n 9591929 (n 9498979 e e) (n 9591979 e e)) (n 9593949 (n 9592959 e e) (n 9593959 e e)))))
    (n 9798949
     (n 9695939
      (n 9598929 (n 9597949 (n 9597595 (n 9596959 e e) e) (n 9597959 e e)) (n 9694939 (n 9598979 e e) (n 9694969 e e)))
      (n 9793929 (n 9791949 (n 9695969 e e) (n 9791959 e e)) (n 9796929 (n 9793979 e e) (n 9796979 e e))))
     (n 9894919
      (n 9893989 (n 9874898 (n 9874878 (n 9798959 e e) e) (n 9893919 e e)) (n 9894878 (n 9894191 e e) (n 9894898 e e)))
      (n 9895919 (n 9895191 (n 9894989 e e) (n 9895898 e e)) (n 9896919 (n 9895989 e e) (n 9896989 e e)))))))

def B8 : Tree :=
  e

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check1 : transition 1 B1 B2 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check2 : transition 2 B2 B3 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check3 : transition 3 B3 B4 = true := by
  simp only [transition,B3,every,Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check4 : transition 4 B4 B5 = true := by
  simp only [transition,B4ll,B4lr,B4l,B4rl,B4rr,B4r,B4,every,Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check5 : transition 5 B5 B6 = true := by
  simp only [transition,B5ll,B5lr,B5l,B5rl,B5rr,B5r,B5,every,Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check6 : transition 6 B6 B7 = true := by
  simp only [transition,B6l,B6r,B6,every,Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem check7 : transition 7 B7 B8 = true := by
  decide +kernel


theorem initial : Covers 1 B1 := by
  intro w hw bad
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hw
  have pos : 0 < x.val := by
    by_contra! hn
    apply bad
    have h := x.built
    rw [show x.val = 0 by omega] at h
    simpa [digits] using h
  have bound := x.small
  rw [show code [x] = x.val by simp [code]]
  interval_cases x.val <;> decide +kernel

theorem eight : Covers 8 B8 := by
  exact advance (advance (advance (advance (advance (advance (advance initial
    check1) check2) check3) check4) check5) check6) check7

theorem enough (xs : List Piece) (h : 8 ≤ xs.length) : Makes (digits xs) 0 := by
  by_contra bad
  have short : ∀ w : List Piece, Bad w → w.length < 8 := by
    intro w
    induction w with
    | nil => simp
    | cons x xs ih =>
      intro hb
      have ht := ih (tailBad hb)
      by_contra! big
      have he : (x :: xs).length = 8 := by simp at big ⊢; omega
      have no := eight _ he hb
      simp [B8,has] at no
  exact (short xs bad).not_ge h

theorem smallValues (s : List ℕ) (hn : 8 ≤ s.length) (h : ∀ x ∈ s, x ≤ 9) :
    Makes s 0 := by
  let p (d : ℕ) : Piece := ⟨[min d 9],min d 9,min_le_right _ _,.digit _ (min_le_right _ _)⟩
  have eq : digits (s.map p) = s := by
    have hx : s.map (fun d => min d 9) = s :=
      List.map_congr_left (g := id) (fun d hd => min_eq_left (h d hd)) |>.trans (List.map_id _)
    have aux (w : List ℕ) : digits (w.map p) = w.map (fun d => min d 9) := by
      induction w with
      | nil => rfl
      | cons d w ih => simp [digits] at ih; simp [digits,p] at ih ⊢; exact ih
    exact (aux s).trans hx
  exact eq ▸ enough (s.map p) (by simpa)

end SmallDigits

open SmallDigits OMA.S_oeis_a288351

theorem OMA.solution : type_of% @OMA.S_oeis_a288351.main := by
  classical
  intro n hn
  unfold OMA.S_oeis_a288351.a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _
  rw [not_not]
  obtain ⟨f,hf,he⟩ := formula (smallValues (List.ofFn (fun i => (s i : ℕ) + 1))
    (by simpa) (by
      intro d hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      have := (s i).isLt
      omega))
  exact ⟨f,hf, by simpa using he⟩
