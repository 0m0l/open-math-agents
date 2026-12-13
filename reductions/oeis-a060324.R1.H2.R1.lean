import OMAReductions.R_oeis_a060324_R1
import Mathlib

/-
  Every n with 2000 < n ≤ 2200 has an explicit prime q such that n * (q + 1) - 1
  is also prime (the defining property of A060324). The leftover is the same
  existence claim for every n > 2200.
-/

namespace OMA.R_oeis_a060324_R1_H2_R1

open OMA.S_oeis_a060324

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_6011 : Nat.Prime 6011 := by norm_num
private theorem prime_6029 : Nat.Prime 6029 := by norm_num
private theorem prime_6047 : Nat.Prime 6047 := by norm_num
private theorem prime_6053 : Nat.Prime 6053 := by norm_num
private theorem prime_6089 : Nat.Prime 6089 := by norm_num
private theorem prime_6101 : Nat.Prime 6101 := by norm_num
private theorem prime_6113 : Nat.Prime 6113 := by norm_num
private theorem prime_6131 : Nat.Prime 6131 := by norm_num
private theorem prime_6143 : Nat.Prime 6143 := by norm_num
private theorem prime_6173 : Nat.Prime 6173 := by norm_num
private theorem prime_6197 : Nat.Prime 6197 := by norm_num
private theorem prime_6203 : Nat.Prime 6203 := by norm_num
private theorem prime_6221 : Nat.Prime 6221 := by norm_num
private theorem prime_6257 : Nat.Prime 6257 := by norm_num
private theorem prime_6263 : Nat.Prime 6263 := by norm_num
private theorem prime_6269 : Nat.Prime 6269 := by norm_num
private theorem prime_6287 : Nat.Prime 6287 := by norm_num
private theorem prime_6299 : Nat.Prime 6299 := by norm_num
private theorem prime_6311 : Nat.Prime 6311 := by norm_num
private theorem prime_6317 : Nat.Prime 6317 := by norm_num
private theorem prime_6323 : Nat.Prime 6323 := by norm_num
private theorem prime_6329 : Nat.Prime 6329 := by norm_num
private theorem prime_6353 : Nat.Prime 6353 := by norm_num
private theorem prime_6359 : Nat.Prime 6359 := by norm_num
private theorem prime_6389 : Nat.Prime 6389 := by norm_num
private theorem prime_6449 : Nat.Prime 6449 := by norm_num
private theorem prime_6473 : Nat.Prime 6473 := by norm_num
private theorem prime_6491 : Nat.Prime 6491 := by norm_num
private theorem prime_6521 : Nat.Prime 6521 := by norm_num
private theorem prime_6551 : Nat.Prime 6551 := by norm_num
private theorem prime_6563 : Nat.Prime 6563 := by norm_num
private theorem prime_6569 : Nat.Prime 6569 := by norm_num
private theorem prime_6581 : Nat.Prime 6581 := by norm_num
private theorem prime_6599 : Nat.Prime 6599 := by norm_num
private theorem prime_8011 : Nat.Prime 8011 := by norm_num
private theorem prime_8059 : Nat.Prime 8059 := by norm_num
private theorem prime_8087 : Nat.Prime 8087 := by norm_num
private theorem prime_8111 : Nat.Prime 8111 := by norm_num
private theorem prime_8123 : Nat.Prime 8123 := by norm_num
private theorem prime_8147 : Nat.Prime 8147 := by norm_num
private theorem prime_8167 : Nat.Prime 8167 := by norm_num
private theorem prime_8171 : Nat.Prime 8171 := by norm_num
private theorem prime_8179 : Nat.Prime 8179 := by norm_num
private theorem prime_8219 : Nat.Prime 8219 := by norm_num
private theorem prime_8243 : Nat.Prime 8243 := by norm_num
private theorem prime_8287 : Nat.Prime 8287 := by norm_num
private theorem prime_8291 : Nat.Prime 8291 := by norm_num
private theorem prime_8311 : Nat.Prime 8311 := by norm_num
private theorem prime_8363 : Nat.Prime 8363 := by norm_num
private theorem prime_8387 : Nat.Prime 8387 := by norm_num
private theorem prime_8419 : Nat.Prime 8419 := by norm_num
private theorem prime_8443 : Nat.Prime 8443 := by norm_num
private theorem prime_8447 : Nat.Prime 8447 := by norm_num
private theorem prime_8467 : Nat.Prime 8467 := by norm_num
private theorem prime_8527 : Nat.Prime 8527 := by norm_num
private theorem prime_8539 : Nat.Prime 8539 := by norm_num
private theorem prime_8543 : Nat.Prime 8543 := by norm_num
private theorem prime_8563 : Nat.Prime 8563 := by norm_num
private theorem prime_8623 : Nat.Prime 8623 := by norm_num
private theorem prime_8627 : Nat.Prime 8627 := by norm_num
private theorem prime_8647 : Nat.Prime 8647 := by norm_num
private theorem prime_8663 : Nat.Prime 8663 := by norm_num
private theorem prime_8699 : Nat.Prime 8699 := by norm_num
private theorem prime_8707 : Nat.Prime 8707 := by norm_num
private theorem prime_8719 : Nat.Prime 8719 := by norm_num
private theorem prime_8731 : Nat.Prime 8731 := by norm_num
private theorem prime_8747 : Nat.Prime 8747 := by norm_num
private theorem prime_8779 : Nat.Prime 8779 := by norm_num
private theorem prime_8783 : Nat.Prime 8783 := by norm_num
private theorem prime_12011 : Nat.Prime 12011 := by norm_num
private theorem prime_12041 : Nat.Prime 12041 := by norm_num
private theorem prime_12071 : Nat.Prime 12071 := by norm_num
private theorem prime_12101 : Nat.Prime 12101 := by norm_num
private theorem prime_12113 : Nat.Prime 12113 := by norm_num
private theorem prime_12119 : Nat.Prime 12119 := by norm_num
private theorem prime_12143 : Nat.Prime 12143 := by norm_num
private theorem prime_12149 : Nat.Prime 12149 := by norm_num
private theorem prime_12161 : Nat.Prime 12161 := by norm_num
private theorem prime_12197 : Nat.Prime 12197 := by norm_num
private theorem prime_12239 : Nat.Prime 12239 := by norm_num
private theorem prime_12281 : Nat.Prime 12281 := by norm_num
private theorem prime_12323 : Nat.Prime 12323 := by norm_num
private theorem prime_12377 : Nat.Prime 12377 := by norm_num
private theorem prime_12401 : Nat.Prime 12401 := by norm_num
private theorem prime_12413 : Nat.Prime 12413 := by norm_num
private theorem prime_12473 : Nat.Prime 12473 := by norm_num
private theorem prime_12479 : Nat.Prime 12479 := by norm_num
private theorem prime_12491 : Nat.Prime 12491 := by norm_num
private theorem prime_12497 : Nat.Prime 12497 := by norm_num
private theorem prime_12503 : Nat.Prime 12503 := by norm_num
private theorem prime_12569 : Nat.Prime 12569 := by norm_num
private theorem prime_12611 : Nat.Prime 12611 := by norm_num
private theorem prime_12641 : Nat.Prime 12641 := by norm_num
private theorem prime_12653 : Nat.Prime 12653 := by norm_num
private theorem prime_12689 : Nat.Prime 12689 := by norm_num
private theorem prime_12713 : Nat.Prime 12713 := by norm_num
private theorem prime_12743 : Nat.Prime 12743 := by norm_num
private theorem prime_12821 : Nat.Prime 12821 := by norm_num
private theorem prime_12893 : Nat.Prime 12893 := by norm_num
private theorem prime_12911 : Nat.Prime 12911 := by norm_num
private theorem prime_12917 : Nat.Prime 12917 := by norm_num
private theorem prime_12923 : Nat.Prime 12923 := by norm_num
private theorem prime_12953 : Nat.Prime 12953 := by norm_num
private theorem prime_12959 : Nat.Prime 12959 := by norm_num
private theorem prime_13001 : Nat.Prime 13001 := by norm_num
private theorem prime_13007 : Nat.Prime 13007 := by norm_num
private theorem prime_13037 : Nat.Prime 13037 := by norm_num
private theorem prime_13109 : Nat.Prime 13109 := by norm_num
private theorem prime_13151 : Nat.Prime 13151 := by norm_num
private theorem prime_13187 : Nat.Prime 13187 := by norm_num
private theorem prime_16007 : Nat.Prime 16007 := by norm_num
private theorem prime_16063 : Nat.Prime 16063 := by norm_num
private theorem prime_16087 : Nat.Prime 16087 := by norm_num
private theorem prime_16103 : Nat.Prime 16103 := by norm_num
private theorem prime_16111 : Nat.Prime 16111 := by norm_num
private theorem prime_16183 : Nat.Prime 16183 := by norm_num
private theorem prime_16231 : Nat.Prime 16231 := by norm_num
private theorem prime_16447 : Nat.Prime 16447 := by norm_num
private theorem prime_16519 : Nat.Prime 16519 := by norm_num
private theorem prime_16567 : Nat.Prime 16567 := by norm_num
private theorem prime_16607 : Nat.Prime 16607 := by norm_num
private theorem prime_16823 : Nat.Prime 16823 := by norm_num
private theorem prime_16903 : Nat.Prime 16903 := by norm_num
private theorem prime_16927 : Nat.Prime 16927 := by norm_num
private theorem prime_17047 : Nat.Prime 17047 := by norm_num
private theorem prime_17159 : Nat.Prime 17159 := by norm_num
private theorem prime_17167 : Nat.Prime 17167 := by norm_num
private theorem prime_17183 : Nat.Prime 17183 := by norm_num
private theorem prime_17207 : Nat.Prime 17207 := by norm_num
private theorem prime_17239 : Nat.Prime 17239 := by norm_num
private theorem prime_17351 : Nat.Prime 17351 := by norm_num
private theorem prime_17359 : Nat.Prime 17359 := by norm_num
private theorem prime_17431 : Nat.Prime 17431 := by norm_num
private theorem prime_24071 : Nat.Prime 24071 := by norm_num
private theorem prime_24107 : Nat.Prime 24107 := by norm_num
private theorem prime_24251 : Nat.Prime 24251 := by norm_num
private theorem prime_24419 : Nat.Prime 24419 := by norm_num
private theorem prime_24551 : Nat.Prime 24551 := by norm_num
private theorem prime_24611 : Nat.Prime 24611 := by norm_num
private theorem prime_24623 : Nat.Prime 24623 := by norm_num
private theorem prime_24683 : Nat.Prime 24683 := by norm_num
private theorem prime_24767 : Nat.Prime 24767 := by norm_num
private theorem prime_24923 : Nat.Prime 24923 := by norm_num
private theorem prime_24971 : Nat.Prime 24971 := by norm_num
private theorem prime_25127 : Nat.Prime 25127 := by norm_num
private theorem prime_25367 : Nat.Prime 25367 := by norm_num
private theorem prime_25463 : Nat.Prime 25463 := by norm_num
private theorem prime_25523 : Nat.Prime 25523 := by norm_num
private theorem prime_25667 : Nat.Prime 25667 := by norm_num
private theorem prime_25679 : Nat.Prime 25679 := by norm_num
private theorem prime_25703 : Nat.Prime 25703 := by norm_num
private theorem prime_25763 : Nat.Prime 25763 := by norm_num
private theorem prime_25931 : Nat.Prime 25931 := by norm_num
private theorem prime_26111 : Nat.Prime 26111 := by norm_num
private theorem prime_26171 : Nat.Prime 26171 := by norm_num
private theorem prime_26183 : Nat.Prime 26183 := by norm_num
private theorem prime_26267 : Nat.Prime 26267 := by norm_num
private theorem prime_26387 : Nat.Prime 26387 := by norm_num
private theorem prime_28069 : Nat.Prime 28069 := by norm_num
private theorem prime_28447 : Nat.Prime 28447 := by norm_num
private theorem prime_28573 : Nat.Prime 28573 := by norm_num
private theorem prime_28867 : Nat.Prime 28867 := by norm_num
private theorem prime_28979 : Nat.Prime 28979 := by norm_num
private theorem prime_29287 : Nat.Prime 29287 := by norm_num
private theorem prime_30491 : Nat.Prime 30491 := by norm_num
private theorem prime_30757 : Nat.Prime 30757 := by norm_num
private theorem prime_36467 : Nat.Prime 36467 := by norm_num
private theorem prime_36899 : Nat.Prime 36899 := by norm_num
private theorem prime_37061 : Nat.Prime 37061 := by norm_num
private theorem prime_37529 : Nat.Prime 37529 := by norm_num
private theorem prime_37781 : Nat.Prime 37781 := by norm_num
private theorem prime_38177 : Nat.Prime 38177 := by norm_num
private theorem prime_38303 : Nat.Prime 38303 := by norm_num
private theorem prime_38321 : Nat.Prime 38321 := by norm_num
private theorem prime_38393 : Nat.Prime 38393 := by norm_num
private theorem prime_38933 : Nat.Prime 38933 := by norm_num
private theorem prime_41959 : Nat.Prime 41959 := by norm_num
private theorem prime_42019 : Nat.Prime 42019 := by norm_num
private theorem prime_42499 : Nat.Prime 42499 := by norm_num
private theorem prime_42859 : Nat.Prime 42859 := by norm_num
private theorem prime_50087 : Nat.Prime 50087 := by norm_num
private theorem prime_50231 : Nat.Prime 50231 := by norm_num
private theorem prime_50951 : Nat.Prime 50951 := by norm_num
private theorem prime_52103 : Nat.Prime 52103 := by norm_num
private theorem prime_52127 : Nat.Prime 52127 := by norm_num
private theorem prime_52583 : Nat.Prime 52583 := by norm_num
private theorem prime_52631 : Nat.Prime 52631 := by norm_num
private theorem prime_61169 : Nat.Prime 61169 := by norm_num
private theorem prime_61469 : Nat.Prime 61469 := by norm_num
private theorem prime_64019 : Nat.Prime 64019 := by norm_num
private theorem prime_64319 : Nat.Prime 64319 := by norm_num
private theorem prime_65579 : Nat.Prime 65579 := by norm_num
private theorem prime_87149 : Nat.Prime 87149 := by norm_num
private theorem prime_98543 : Nat.Prime 98543 := by norm_num
private theorem prime_100271 : Nat.Prime 100271 := by norm_num
private theorem prime_103919 : Nat.Prime 103919 := by norm_num
private theorem prime_109943 : Nat.Prime 109943 := by norm_num
private theorem prime_153071 : Nat.Prime 153071 := by norm_num
private theorem prime_173039 : Nat.Prime 173039 := by norm_num
private theorem prime_179591 : Nat.Prime 179591 := by norm_num

private theorem exists_2001 : ∃ q : ℕ, Good 2001 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2001 * (7 + 1) - 1)
    rw [show 2001 * (7 + 1) - 1 = 16007 by norm_num]
    exact prime_16007⟩
private theorem exists_2002 : ∃ q : ℕ, Good 2002 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2002 * (5 + 1) - 1)
    rw [show 2002 * (5 + 1) - 1 = 12011 by norm_num]
    exact prime_12011⟩
private theorem exists_2003 : ∃ q : ℕ, Good 2003 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2003 * (3 + 1) - 1)
    rw [show 2003 * (3 + 1) - 1 = 8011 by norm_num]
    exact prime_8011⟩
private theorem exists_2004 : ∃ q : ℕ, Good 2004 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2004 * (2 + 1) - 1)
    rw [show 2004 * (2 + 1) - 1 = 6011 by norm_num]
    exact prime_6011⟩
private theorem exists_2005 : ∃ q : ℕ, Good 2005 q :=
  ⟨13, prime_13, by
    change Nat.Prime (2005 * (13 + 1) - 1)
    rw [show 2005 * (13 + 1) - 1 = 28069 by norm_num]
    exact prime_28069⟩
private theorem exists_2006 : ∃ q : ℕ, Good 2006 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2006 * (11 + 1) - 1)
    rw [show 2006 * (11 + 1) - 1 = 24071 by norm_num]
    exact prime_24071⟩
private theorem exists_2007 : ∃ q : ℕ, Good 2007 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2007 * (5 + 1) - 1)
    rw [show 2007 * (5 + 1) - 1 = 12041 by norm_num]
    exact prime_12041⟩
private theorem exists_2008 : ∃ q : ℕ, Good 2008 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2008 * (7 + 1) - 1)
    rw [show 2008 * (7 + 1) - 1 = 16063 by norm_num]
    exact prime_16063⟩
private theorem exists_2009 : ∃ q : ℕ, Good 2009 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2009 * (11 + 1) - 1)
    rw [show 2009 * (11 + 1) - 1 = 24107 by norm_num]
    exact prime_24107⟩
private theorem exists_2010 : ∃ q : ℕ, Good 2010 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2010 * (2 + 1) - 1)
    rw [show 2010 * (2 + 1) - 1 = 6029 by norm_num]
    exact prime_6029⟩
private theorem exists_2011 : ∃ q : ℕ, Good 2011 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2011 * (7 + 1) - 1)
    rw [show 2011 * (7 + 1) - 1 = 16087 by norm_num]
    exact prime_16087⟩
private theorem exists_2012 : ∃ q : ℕ, Good 2012 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2012 * (5 + 1) - 1)
    rw [show 2012 * (5 + 1) - 1 = 12071 by norm_num]
    exact prime_12071⟩
private theorem exists_2013 : ∃ q : ℕ, Good 2013 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2013 * (7 + 1) - 1)
    rw [show 2013 * (7 + 1) - 1 = 16103 by norm_num]
    exact prime_16103⟩
private theorem exists_2014 : ∃ q : ℕ, Good 2014 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2014 * (7 + 1) - 1)
    rw [show 2014 * (7 + 1) - 1 = 16111 by norm_num]
    exact prime_16111⟩
private theorem exists_2015 : ∃ q : ℕ, Good 2015 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2015 * (3 + 1) - 1)
    rw [show 2015 * (3 + 1) - 1 = 8059 by norm_num]
    exact prime_8059⟩
private theorem exists_2016 : ∃ q : ℕ, Good 2016 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2016 * (2 + 1) - 1)
    rw [show 2016 * (2 + 1) - 1 = 6047 by norm_num]
    exact prime_6047⟩
private theorem exists_2017 : ∃ q : ℕ, Good 2017 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2017 * (5 + 1) - 1)
    rw [show 2017 * (5 + 1) - 1 = 12101 by norm_num]
    exact prime_12101⟩
private theorem exists_2018 : ∃ q : ℕ, Good 2018 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2018 * (2 + 1) - 1)
    rw [show 2018 * (2 + 1) - 1 = 6053 by norm_num]
    exact prime_6053⟩
private theorem exists_2019 : ∃ q : ℕ, Good 2019 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2019 * (5 + 1) - 1)
    rw [show 2019 * (5 + 1) - 1 = 12113 by norm_num]
    exact prime_12113⟩
private theorem exists_2020 : ∃ q : ℕ, Good 2020 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2020 * (5 + 1) - 1)
    rw [show 2020 * (5 + 1) - 1 = 12119 by norm_num]
    exact prime_12119⟩
private theorem exists_2021 : ∃ q : ℕ, Good 2021 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2021 * (11 + 1) - 1)
    rw [show 2021 * (11 + 1) - 1 = 24251 by norm_num]
    exact prime_24251⟩
private theorem exists_2022 : ∃ q : ℕ, Good 2022 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2022 * (3 + 1) - 1)
    rw [show 2022 * (3 + 1) - 1 = 8087 by norm_num]
    exact prime_8087⟩
private theorem exists_2023 : ∃ q : ℕ, Good 2023 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2023 * (7 + 1) - 1)
    rw [show 2023 * (7 + 1) - 1 = 16183 by norm_num]
    exact prime_16183⟩
private theorem exists_2024 : ∃ q : ℕ, Good 2024 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2024 * (5 + 1) - 1)
    rw [show 2024 * (5 + 1) - 1 = 12143 by norm_num]
    exact prime_12143⟩
private theorem exists_2025 : ∃ q : ℕ, Good 2025 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2025 * (5 + 1) - 1)
    rw [show 2025 * (5 + 1) - 1 = 12149 by norm_num]
    exact prime_12149⟩
private theorem exists_2026 : ∃ q : ℕ, Good 2026 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2026 * (17 + 1) - 1)
    rw [show 2026 * (17 + 1) - 1 = 36467 by norm_num]
    exact prime_36467⟩
private theorem exists_2027 : ∃ q : ℕ, Good 2027 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2027 * (5 + 1) - 1)
    rw [show 2027 * (5 + 1) - 1 = 12161 by norm_num]
    exact prime_12161⟩
private theorem exists_2028 : ∃ q : ℕ, Good 2028 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2028 * (3 + 1) - 1)
    rw [show 2028 * (3 + 1) - 1 = 8111 by norm_num]
    exact prime_8111⟩
private theorem exists_2029 : ∃ q : ℕ, Good 2029 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2029 * (7 + 1) - 1)
    rw [show 2029 * (7 + 1) - 1 = 16231 by norm_num]
    exact prime_16231⟩
private theorem exists_2030 : ∃ q : ℕ, Good 2030 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2030 * (2 + 1) - 1)
    rw [show 2030 * (2 + 1) - 1 = 6089 by norm_num]
    exact prime_6089⟩
private theorem exists_2031 : ∃ q : ℕ, Good 2031 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2031 * (3 + 1) - 1)
    rw [show 2031 * (3 + 1) - 1 = 8123 by norm_num]
    exact prime_8123⟩
private theorem exists_2032 : ∃ q : ℕ, Good 2032 q :=
  ⟨13, prime_13, by
    change Nat.Prime (2032 * (13 + 1) - 1)
    rw [show 2032 * (13 + 1) - 1 = 28447 by norm_num]
    exact prime_28447⟩
private theorem exists_2033 : ∃ q : ℕ, Good 2033 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2033 * (5 + 1) - 1)
    rw [show 2033 * (5 + 1) - 1 = 12197 by norm_num]
    exact prime_12197⟩
private theorem exists_2034 : ∃ q : ℕ, Good 2034 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2034 * (2 + 1) - 1)
    rw [show 2034 * (2 + 1) - 1 = 6101 by norm_num]
    exact prime_6101⟩
private theorem exists_2035 : ∃ q : ℕ, Good 2035 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2035 * (11 + 1) - 1)
    rw [show 2035 * (11 + 1) - 1 = 24419 by norm_num]
    exact prime_24419⟩
private theorem exists_2036 : ∃ q : ℕ, Good 2036 q :=
  ⟨53, prime_53, by
    change Nat.Prime (2036 * (53 + 1) - 1)
    rw [show 2036 * (53 + 1) - 1 = 109943 by norm_num]
    exact prime_109943⟩
private theorem exists_2037 : ∃ q : ℕ, Good 2037 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2037 * (3 + 1) - 1)
    rw [show 2037 * (3 + 1) - 1 = 8147 by norm_num]
    exact prime_8147⟩
private theorem exists_2038 : ∃ q : ℕ, Good 2038 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2038 * (2 + 1) - 1)
    rw [show 2038 * (2 + 1) - 1 = 6113 by norm_num]
    exact prime_6113⟩
private theorem exists_2039 : ∃ q : ℕ, Good 2039 q :=
  ⟨29, prime_29, by
    change Nat.Prime (2039 * (29 + 1) - 1)
    rw [show 2039 * (29 + 1) - 1 = 61169 by norm_num]
    exact prime_61169⟩
private theorem exists_2040 : ∃ q : ℕ, Good 2040 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2040 * (5 + 1) - 1)
    rw [show 2040 * (5 + 1) - 1 = 12239 by norm_num]
    exact prime_12239⟩
private theorem exists_2041 : ∃ q : ℕ, Good 2041 q :=
  ⟨13, prime_13, by
    change Nat.Prime (2041 * (13 + 1) - 1)
    rw [show 2041 * (13 + 1) - 1 = 28573 by norm_num]
    exact prime_28573⟩
private theorem exists_2042 : ∃ q : ℕ, Good 2042 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2042 * (3 + 1) - 1)
    rw [show 2042 * (3 + 1) - 1 = 8167 by norm_num]
    exact prime_8167⟩
private theorem exists_2043 : ∃ q : ℕ, Good 2043 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2043 * (3 + 1) - 1)
    rw [show 2043 * (3 + 1) - 1 = 8171 by norm_num]
    exact prime_8171⟩
private theorem exists_2044 : ∃ q : ℕ, Good 2044 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2044 * (2 + 1) - 1)
    rw [show 2044 * (2 + 1) - 1 = 6131 by norm_num]
    exact prime_6131⟩
private theorem exists_2045 : ∃ q : ℕ, Good 2045 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2045 * (3 + 1) - 1)
    rw [show 2045 * (3 + 1) - 1 = 8179 by norm_num]
    exact prime_8179⟩
private theorem exists_2046 : ∃ q : ℕ, Good 2046 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2046 * (11 + 1) - 1)
    rw [show 2046 * (11 + 1) - 1 = 24551 by norm_num]
    exact prime_24551⟩
private theorem exists_2047 : ∃ q : ℕ, Good 2047 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2047 * (5 + 1) - 1)
    rw [show 2047 * (5 + 1) - 1 = 12281 by norm_num]
    exact prime_12281⟩
private theorem exists_2048 : ∃ q : ℕ, Good 2048 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2048 * (2 + 1) - 1)
    rw [show 2048 * (2 + 1) - 1 = 6143 by norm_num]
    exact prime_6143⟩
private theorem exists_2049 : ∃ q : ℕ, Good 2049 q :=
  ⟨29, prime_29, by
    change Nat.Prime (2049 * (29 + 1) - 1)
    rw [show 2049 * (29 + 1) - 1 = 61469 by norm_num]
    exact prime_61469⟩
private theorem exists_2050 : ∃ q : ℕ, Good 2050 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2050 * (17 + 1) - 1)
    rw [show 2050 * (17 + 1) - 1 = 36899 by norm_num]
    exact prime_36899⟩
private theorem exists_2051 : ∃ q : ℕ, Good 2051 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2051 * (11 + 1) - 1)
    rw [show 2051 * (11 + 1) - 1 = 24611 by norm_num]
    exact prime_24611⟩
private theorem exists_2052 : ∃ q : ℕ, Good 2052 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2052 * (11 + 1) - 1)
    rw [show 2052 * (11 + 1) - 1 = 24623 by norm_num]
    exact prime_24623⟩
private theorem exists_2053 : ∃ q : ℕ, Good 2053 q :=
  ⟨47, prime_47, by
    change Nat.Prime (2053 * (47 + 1) - 1)
    rw [show 2053 * (47 + 1) - 1 = 98543 by norm_num]
    exact prime_98543⟩
private theorem exists_2054 : ∃ q : ℕ, Good 2054 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2054 * (5 + 1) - 1)
    rw [show 2054 * (5 + 1) - 1 = 12323 by norm_num]
    exact prime_12323⟩
private theorem exists_2055 : ∃ q : ℕ, Good 2055 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2055 * (3 + 1) - 1)
    rw [show 2055 * (3 + 1) - 1 = 8219 by norm_num]
    exact prime_8219⟩
private theorem exists_2056 : ∃ q : ℕ, Good 2056 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2056 * (7 + 1) - 1)
    rw [show 2056 * (7 + 1) - 1 = 16447 by norm_num]
    exact prime_16447⟩
private theorem exists_2057 : ∃ q : ℕ, Good 2057 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2057 * (11 + 1) - 1)
    rw [show 2057 * (11 + 1) - 1 = 24683 by norm_num]
    exact prime_24683⟩
private theorem exists_2058 : ∃ q : ℕ, Good 2058 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2058 * (2 + 1) - 1)
    rw [show 2058 * (2 + 1) - 1 = 6173 by norm_num]
    exact prime_6173⟩
private theorem exists_2059 : ∃ q : ℕ, Good 2059 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2059 * (17 + 1) - 1)
    rw [show 2059 * (17 + 1) - 1 = 37061 by norm_num]
    exact prime_37061⟩
private theorem exists_2060 : ∃ q : ℕ, Good 2060 q :=
  ⟨83, prime_83, by
    change Nat.Prime (2060 * (83 + 1) - 1)
    rw [show 2060 * (83 + 1) - 1 = 173039 by norm_num]
    exact prime_173039⟩
private theorem exists_2061 : ∃ q : ℕ, Good 2061 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2061 * (3 + 1) - 1)
    rw [show 2061 * (3 + 1) - 1 = 8243 by norm_num]
    exact prime_8243⟩
private theorem exists_2062 : ∃ q : ℕ, Good 2062 q :=
  ⟨13, prime_13, by
    change Nat.Prime (2062 * (13 + 1) - 1)
    rw [show 2062 * (13 + 1) - 1 = 28867 by norm_num]
    exact prime_28867⟩
private theorem exists_2063 : ∃ q : ℕ, Good 2063 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2063 * (5 + 1) - 1)
    rw [show 2063 * (5 + 1) - 1 = 12377 by norm_num]
    exact prime_12377⟩
private theorem exists_2064 : ∃ q : ℕ, Good 2064 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2064 * (11 + 1) - 1)
    rw [show 2064 * (11 + 1) - 1 = 24767 by norm_num]
    exact prime_24767⟩
private theorem exists_2065 : ∃ q : ℕ, Good 2065 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2065 * (7 + 1) - 1)
    rw [show 2065 * (7 + 1) - 1 = 16519 by norm_num]
    exact prime_16519⟩
private theorem exists_2066 : ∃ q : ℕ, Good 2066 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2066 * (2 + 1) - 1)
    rw [show 2066 * (2 + 1) - 1 = 6197 by norm_num]
    exact prime_6197⟩
private theorem exists_2067 : ∃ q : ℕ, Good 2067 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2067 * (5 + 1) - 1)
    rw [show 2067 * (5 + 1) - 1 = 12401 by norm_num]
    exact prime_12401⟩
private theorem exists_2068 : ∃ q : ℕ, Good 2068 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2068 * (2 + 1) - 1)
    rw [show 2068 * (2 + 1) - 1 = 6203 by norm_num]
    exact prime_6203⟩
private theorem exists_2069 : ∃ q : ℕ, Good 2069 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2069 * (5 + 1) - 1)
    rw [show 2069 * (5 + 1) - 1 = 12413 by norm_num]
    exact prime_12413⟩
private theorem exists_2070 : ∃ q : ℕ, Good 2070 q :=
  ⟨13, prime_13, by
    change Nat.Prime (2070 * (13 + 1) - 1)
    rw [show 2070 * (13 + 1) - 1 = 28979 by norm_num]
    exact prime_28979⟩
private theorem exists_2071 : ∃ q : ℕ, Good 2071 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2071 * (7 + 1) - 1)
    rw [show 2071 * (7 + 1) - 1 = 16567 by norm_num]
    exact prime_16567⟩
private theorem exists_2072 : ∃ q : ℕ, Good 2072 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2072 * (3 + 1) - 1)
    rw [show 2072 * (3 + 1) - 1 = 8287 by norm_num]
    exact prime_8287⟩
private theorem exists_2073 : ∃ q : ℕ, Good 2073 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2073 * (3 + 1) - 1)
    rw [show 2073 * (3 + 1) - 1 = 8291 by norm_num]
    exact prime_8291⟩
private theorem exists_2074 : ∃ q : ℕ, Good 2074 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2074 * (2 + 1) - 1)
    rw [show 2074 * (2 + 1) - 1 = 6221 by norm_num]
    exact prime_6221⟩
private theorem exists_2075 : ∃ q : ℕ, Good 2075 q :=
  ⟨41, prime_41, by
    change Nat.Prime (2075 * (41 + 1) - 1)
    rw [show 2075 * (41 + 1) - 1 = 87149 by norm_num]
    exact prime_87149⟩
private theorem exists_2076 : ∃ q : ℕ, Good 2076 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2076 * (7 + 1) - 1)
    rw [show 2076 * (7 + 1) - 1 = 16607 by norm_num]
    exact prime_16607⟩
private theorem exists_2077 : ∃ q : ℕ, Good 2077 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2077 * (11 + 1) - 1)
    rw [show 2077 * (11 + 1) - 1 = 24923 by norm_num]
    exact prime_24923⟩
private theorem exists_2078 : ∃ q : ℕ, Good 2078 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2078 * (3 + 1) - 1)
    rw [show 2078 * (3 + 1) - 1 = 8311 by norm_num]
    exact prime_8311⟩
private theorem exists_2079 : ∃ q : ℕ, Good 2079 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2079 * (5 + 1) - 1)
    rw [show 2079 * (5 + 1) - 1 = 12473 by norm_num]
    exact prime_12473⟩
private theorem exists_2080 : ∃ q : ℕ, Good 2080 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2080 * (5 + 1) - 1)
    rw [show 2080 * (5 + 1) - 1 = 12479 by norm_num]
    exact prime_12479⟩
private theorem exists_2081 : ∃ q : ℕ, Good 2081 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2081 * (11 + 1) - 1)
    rw [show 2081 * (11 + 1) - 1 = 24971 by norm_num]
    exact prime_24971⟩
private theorem exists_2082 : ∃ q : ℕ, Good 2082 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2082 * (5 + 1) - 1)
    rw [show 2082 * (5 + 1) - 1 = 12491 by norm_num]
    exact prime_12491⟩
private theorem exists_2083 : ∃ q : ℕ, Good 2083 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2083 * (5 + 1) - 1)
    rw [show 2083 * (5 + 1) - 1 = 12497 by norm_num]
    exact prime_12497⟩
private theorem exists_2084 : ∃ q : ℕ, Good 2084 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2084 * (5 + 1) - 1)
    rw [show 2084 * (5 + 1) - 1 = 12503 by norm_num]
    exact prime_12503⟩
private theorem exists_2085 : ∃ q : ℕ, Good 2085 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2085 * (17 + 1) - 1)
    rw [show 2085 * (17 + 1) - 1 = 37529 by norm_num]
    exact prime_37529⟩
private theorem exists_2086 : ∃ q : ℕ, Good 2086 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2086 * (2 + 1) - 1)
    rw [show 2086 * (2 + 1) - 1 = 6257 by norm_num]
    exact prime_6257⟩
private theorem exists_2087 : ∃ q : ℕ, Good 2087 q :=
  ⟨23, prime_23, by
    change Nat.Prime (2087 * (23 + 1) - 1)
    rw [show 2087 * (23 + 1) - 1 = 50087 by norm_num]
    exact prime_50087⟩
private theorem exists_2088 : ∃ q : ℕ, Good 2088 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2088 * (2 + 1) - 1)
    rw [show 2088 * (2 + 1) - 1 = 6263 by norm_num]
    exact prime_6263⟩
private theorem exists_2089 : ∃ q : ℕ, Good 2089 q :=
  ⟨47, prime_47, by
    change Nat.Prime (2089 * (47 + 1) - 1)
    rw [show 2089 * (47 + 1) - 1 = 100271 by norm_num]
    exact prime_100271⟩
private theorem exists_2090 : ∃ q : ℕ, Good 2090 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2090 * (2 + 1) - 1)
    rw [show 2090 * (2 + 1) - 1 = 6269 by norm_num]
    exact prime_6269⟩
private theorem exists_2091 : ∃ q : ℕ, Good 2091 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2091 * (3 + 1) - 1)
    rw [show 2091 * (3 + 1) - 1 = 8363 by norm_num]
    exact prime_8363⟩
private theorem exists_2092 : ∃ q : ℕ, Good 2092 q :=
  ⟨13, prime_13, by
    change Nat.Prime (2092 * (13 + 1) - 1)
    rw [show 2092 * (13 + 1) - 1 = 29287 by norm_num]
    exact prime_29287⟩
private theorem exists_2093 : ∃ q : ℕ, Good 2093 q :=
  ⟨23, prime_23, by
    change Nat.Prime (2093 * (23 + 1) - 1)
    rw [show 2093 * (23 + 1) - 1 = 50231 by norm_num]
    exact prime_50231⟩
private theorem exists_2094 : ∃ q : ℕ, Good 2094 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2094 * (11 + 1) - 1)
    rw [show 2094 * (11 + 1) - 1 = 25127 by norm_num]
    exact prime_25127⟩
private theorem exists_2095 : ∃ q : ℕ, Good 2095 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2095 * (5 + 1) - 1)
    rw [show 2095 * (5 + 1) - 1 = 12569 by norm_num]
    exact prime_12569⟩
private theorem exists_2096 : ∃ q : ℕ, Good 2096 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2096 * (2 + 1) - 1)
    rw [show 2096 * (2 + 1) - 1 = 6287 by norm_num]
    exact prime_6287⟩
private theorem exists_2097 : ∃ q : ℕ, Good 2097 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2097 * (3 + 1) - 1)
    rw [show 2097 * (3 + 1) - 1 = 8387 by norm_num]
    exact prime_8387⟩
private theorem exists_2098 : ∃ q : ℕ, Good 2098 q :=
  ⟨19, prime_19, by
    change Nat.Prime (2098 * (19 + 1) - 1)
    rw [show 2098 * (19 + 1) - 1 = 41959 by norm_num]
    exact prime_41959⟩
private theorem exists_2099 : ∃ q : ℕ, Good 2099 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2099 * (17 + 1) - 1)
    rw [show 2099 * (17 + 1) - 1 = 37781 by norm_num]
    exact prime_37781⟩
private theorem exists_2100 : ∃ q : ℕ, Good 2100 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2100 * (2 + 1) - 1)
    rw [show 2100 * (2 + 1) - 1 = 6299 by norm_num]
    exact prime_6299⟩
private theorem exists_2101 : ∃ q : ℕ, Good 2101 q :=
  ⟨19, prime_19, by
    change Nat.Prime (2101 * (19 + 1) - 1)
    rw [show 2101 * (19 + 1) - 1 = 42019 by norm_num]
    exact prime_42019⟩
private theorem exists_2102 : ∃ q : ℕ, Good 2102 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2102 * (5 + 1) - 1)
    rw [show 2102 * (5 + 1) - 1 = 12611 by norm_num]
    exact prime_12611⟩
private theorem exists_2103 : ∃ q : ℕ, Good 2103 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2103 * (7 + 1) - 1)
    rw [show 2103 * (7 + 1) - 1 = 16823 by norm_num]
    exact prime_16823⟩
private theorem exists_2104 : ∃ q : ℕ, Good 2104 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2104 * (2 + 1) - 1)
    rw [show 2104 * (2 + 1) - 1 = 6311 by norm_num]
    exact prime_6311⟩
private theorem exists_2105 : ∃ q : ℕ, Good 2105 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2105 * (3 + 1) - 1)
    rw [show 2105 * (3 + 1) - 1 = 8419 by norm_num]
    exact prime_8419⟩
private theorem exists_2106 : ∃ q : ℕ, Good 2106 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2106 * (2 + 1) - 1)
    rw [show 2106 * (2 + 1) - 1 = 6317 by norm_num]
    exact prime_6317⟩
private theorem exists_2107 : ∃ q : ℕ, Good 2107 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2107 * (5 + 1) - 1)
    rw [show 2107 * (5 + 1) - 1 = 12641 by norm_num]
    exact prime_12641⟩
private theorem exists_2108 : ∃ q : ℕ, Good 2108 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2108 * (2 + 1) - 1)
    rw [show 2108 * (2 + 1) - 1 = 6323 by norm_num]
    exact prime_6323⟩
private theorem exists_2109 : ∃ q : ℕ, Good 2109 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2109 * (5 + 1) - 1)
    rw [show 2109 * (5 + 1) - 1 = 12653 by norm_num]
    exact prime_12653⟩
private theorem exists_2110 : ∃ q : ℕ, Good 2110 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2110 * (2 + 1) - 1)
    rw [show 2110 * (2 + 1) - 1 = 6329 by norm_num]
    exact prime_6329⟩
private theorem exists_2111 : ∃ q : ℕ, Good 2111 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2111 * (3 + 1) - 1)
    rw [show 2111 * (3 + 1) - 1 = 8443 by norm_num]
    exact prime_8443⟩
private theorem exists_2112 : ∃ q : ℕ, Good 2112 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2112 * (3 + 1) - 1)
    rw [show 2112 * (3 + 1) - 1 = 8447 by norm_num]
    exact prime_8447⟩
private theorem exists_2113 : ∃ q : ℕ, Good 2113 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2113 * (7 + 1) - 1)
    rw [show 2113 * (7 + 1) - 1 = 16903 by norm_num]
    exact prime_16903⟩
private theorem exists_2114 : ∃ q : ℕ, Good 2114 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2114 * (11 + 1) - 1)
    rw [show 2114 * (11 + 1) - 1 = 25367 by norm_num]
    exact prime_25367⟩
private theorem exists_2115 : ∃ q : ℕ, Good 2115 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2115 * (5 + 1) - 1)
    rw [show 2115 * (5 + 1) - 1 = 12689 by norm_num]
    exact prime_12689⟩
private theorem exists_2116 : ∃ q : ℕ, Good 2116 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2116 * (7 + 1) - 1)
    rw [show 2116 * (7 + 1) - 1 = 16927 by norm_num]
    exact prime_16927⟩
private theorem exists_2117 : ∃ q : ℕ, Good 2117 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2117 * (3 + 1) - 1)
    rw [show 2117 * (3 + 1) - 1 = 8467 by norm_num]
    exact prime_8467⟩
private theorem exists_2118 : ∃ q : ℕ, Good 2118 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2118 * (2 + 1) - 1)
    rw [show 2118 * (2 + 1) - 1 = 6353 by norm_num]
    exact prime_6353⟩
private theorem exists_2119 : ∃ q : ℕ, Good 2119 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2119 * (5 + 1) - 1)
    rw [show 2119 * (5 + 1) - 1 = 12713 by norm_num]
    exact prime_12713⟩
private theorem exists_2120 : ∃ q : ℕ, Good 2120 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2120 * (2 + 1) - 1)
    rw [show 2120 * (2 + 1) - 1 = 6359 by norm_num]
    exact prime_6359⟩
private theorem exists_2121 : ∃ q : ℕ, Good 2121 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2121 * (17 + 1) - 1)
    rw [show 2121 * (17 + 1) - 1 = 38177 by norm_num]
    exact prime_38177⟩
private theorem exists_2122 : ∃ q : ℕ, Good 2122 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2122 * (11 + 1) - 1)
    rw [show 2122 * (11 + 1) - 1 = 25463 by norm_num]
    exact prime_25463⟩
private theorem exists_2123 : ∃ q : ℕ, Good 2123 q :=
  ⟨23, prime_23, by
    change Nat.Prime (2123 * (23 + 1) - 1)
    rw [show 2123 * (23 + 1) - 1 = 50951 by norm_num]
    exact prime_50951⟩
private theorem exists_2124 : ∃ q : ℕ, Good 2124 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2124 * (5 + 1) - 1)
    rw [show 2124 * (5 + 1) - 1 = 12743 by norm_num]
    exact prime_12743⟩
private theorem exists_2125 : ∃ q : ℕ, Good 2125 q :=
  ⟨19, prime_19, by
    change Nat.Prime (2125 * (19 + 1) - 1)
    rw [show 2125 * (19 + 1) - 1 = 42499 by norm_num]
    exact prime_42499⟩
private theorem exists_2126 : ∃ q : ℕ, Good 2126 q :=
  ⟨71, prime_71, by
    change Nat.Prime (2126 * (71 + 1) - 1)
    rw [show 2126 * (71 + 1) - 1 = 153071 by norm_num]
    exact prime_153071⟩
private theorem exists_2127 : ∃ q : ℕ, Good 2127 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2127 * (11 + 1) - 1)
    rw [show 2127 * (11 + 1) - 1 = 25523 by norm_num]
    exact prime_25523⟩
private theorem exists_2128 : ∃ q : ℕ, Good 2128 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2128 * (17 + 1) - 1)
    rw [show 2128 * (17 + 1) - 1 = 38303 by norm_num]
    exact prime_38303⟩
private theorem exists_2129 : ∃ q : ℕ, Good 2129 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2129 * (17 + 1) - 1)
    rw [show 2129 * (17 + 1) - 1 = 38321 by norm_num]
    exact prime_38321⟩
private theorem exists_2130 : ∃ q : ℕ, Good 2130 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2130 * (2 + 1) - 1)
    rw [show 2130 * (2 + 1) - 1 = 6389 by norm_num]
    exact prime_6389⟩
private theorem exists_2131 : ∃ q : ℕ, Good 2131 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2131 * (7 + 1) - 1)
    rw [show 2131 * (7 + 1) - 1 = 17047 by norm_num]
    exact prime_17047⟩
private theorem exists_2132 : ∃ q : ℕ, Good 2132 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2132 * (3 + 1) - 1)
    rw [show 2132 * (3 + 1) - 1 = 8527 by norm_num]
    exact prime_8527⟩
private theorem exists_2133 : ∃ q : ℕ, Good 2133 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2133 * (17 + 1) - 1)
    rw [show 2133 * (17 + 1) - 1 = 38393 by norm_num]
    exact prime_38393⟩
private theorem exists_2134 : ∃ q : ℕ, Good 2134 q :=
  ⟨29, prime_29, by
    change Nat.Prime (2134 * (29 + 1) - 1)
    rw [show 2134 * (29 + 1) - 1 = 64019 by norm_num]
    exact prime_64019⟩
private theorem exists_2135 : ∃ q : ℕ, Good 2135 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2135 * (3 + 1) - 1)
    rw [show 2135 * (3 + 1) - 1 = 8539 by norm_num]
    exact prime_8539⟩
private theorem exists_2136 : ∃ q : ℕ, Good 2136 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2136 * (3 + 1) - 1)
    rw [show 2136 * (3 + 1) - 1 = 8543 by norm_num]
    exact prime_8543⟩
private theorem exists_2137 : ∃ q : ℕ, Good 2137 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2137 * (5 + 1) - 1)
    rw [show 2137 * (5 + 1) - 1 = 12821 by norm_num]
    exact prime_12821⟩
private theorem exists_2138 : ∃ q : ℕ, Good 2138 q :=
  ⟨83, prime_83, by
    change Nat.Prime (2138 * (83 + 1) - 1)
    rw [show 2138 * (83 + 1) - 1 = 179591 by norm_num]
    exact prime_179591⟩
private theorem exists_2139 : ∃ q : ℕ, Good 2139 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2139 * (11 + 1) - 1)
    rw [show 2139 * (11 + 1) - 1 = 25667 by norm_num]
    exact prime_25667⟩
private theorem exists_2140 : ∃ q : ℕ, Good 2140 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2140 * (11 + 1) - 1)
    rw [show 2140 * (11 + 1) - 1 = 25679 by norm_num]
    exact prime_25679⟩
private theorem exists_2141 : ∃ q : ℕ, Good 2141 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2141 * (3 + 1) - 1)
    rw [show 2141 * (3 + 1) - 1 = 8563 by norm_num]
    exact prime_8563⟩
private theorem exists_2142 : ∃ q : ℕ, Good 2142 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2142 * (11 + 1) - 1)
    rw [show 2142 * (11 + 1) - 1 = 25703 by norm_num]
    exact prime_25703⟩
private theorem exists_2143 : ∃ q : ℕ, Good 2143 q :=
  ⟨19, prime_19, by
    change Nat.Prime (2143 * (19 + 1) - 1)
    rw [show 2143 * (19 + 1) - 1 = 42859 by norm_num]
    exact prime_42859⟩
private theorem exists_2144 : ∃ q : ℕ, Good 2144 q :=
  ⟨29, prime_29, by
    change Nat.Prime (2144 * (29 + 1) - 1)
    rw [show 2144 * (29 + 1) - 1 = 64319 by norm_num]
    exact prime_64319⟩
private theorem exists_2145 : ∃ q : ℕ, Good 2145 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2145 * (7 + 1) - 1)
    rw [show 2145 * (7 + 1) - 1 = 17159 by norm_num]
    exact prime_17159⟩
private theorem exists_2146 : ∃ q : ℕ, Good 2146 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2146 * (7 + 1) - 1)
    rw [show 2146 * (7 + 1) - 1 = 17167 by norm_num]
    exact prime_17167⟩
private theorem exists_2147 : ∃ q : ℕ, Good 2147 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2147 * (11 + 1) - 1)
    rw [show 2147 * (11 + 1) - 1 = 25763 by norm_num]
    exact prime_25763⟩
private theorem exists_2148 : ∃ q : ℕ, Good 2148 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2148 * (7 + 1) - 1)
    rw [show 2148 * (7 + 1) - 1 = 17183 by norm_num]
    exact prime_17183⟩
private theorem exists_2149 : ∃ q : ℕ, Good 2149 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2149 * (5 + 1) - 1)
    rw [show 2149 * (5 + 1) - 1 = 12893 by norm_num]
    exact prime_12893⟩
private theorem exists_2150 : ∃ q : ℕ, Good 2150 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2150 * (2 + 1) - 1)
    rw [show 2150 * (2 + 1) - 1 = 6449 by norm_num]
    exact prime_6449⟩
private theorem exists_2151 : ∃ q : ℕ, Good 2151 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2151 * (7 + 1) - 1)
    rw [show 2151 * (7 + 1) - 1 = 17207 by norm_num]
    exact prime_17207⟩
private theorem exists_2152 : ∃ q : ℕ, Good 2152 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2152 * (5 + 1) - 1)
    rw [show 2152 * (5 + 1) - 1 = 12911 by norm_num]
    exact prime_12911⟩
private theorem exists_2153 : ∃ q : ℕ, Good 2153 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2153 * (5 + 1) - 1)
    rw [show 2153 * (5 + 1) - 1 = 12917 by norm_num]
    exact prime_12917⟩
private theorem exists_2154 : ∃ q : ℕ, Good 2154 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2154 * (5 + 1) - 1)
    rw [show 2154 * (5 + 1) - 1 = 12923 by norm_num]
    exact prime_12923⟩
private theorem exists_2155 : ∃ q : ℕ, Good 2155 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2155 * (7 + 1) - 1)
    rw [show 2155 * (7 + 1) - 1 = 17239 by norm_num]
    exact prime_17239⟩
private theorem exists_2156 : ∃ q : ℕ, Good 2156 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2156 * (3 + 1) - 1)
    rw [show 2156 * (3 + 1) - 1 = 8623 by norm_num]
    exact prime_8623⟩
private theorem exists_2157 : ∃ q : ℕ, Good 2157 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2157 * (3 + 1) - 1)
    rw [show 2157 * (3 + 1) - 1 = 8627 by norm_num]
    exact prime_8627⟩
private theorem exists_2158 : ∃ q : ℕ, Good 2158 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2158 * (2 + 1) - 1)
    rw [show 2158 * (2 + 1) - 1 = 6473 by norm_num]
    exact prime_6473⟩
private theorem exists_2159 : ∃ q : ℕ, Good 2159 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2159 * (5 + 1) - 1)
    rw [show 2159 * (5 + 1) - 1 = 12953 by norm_num]
    exact prime_12953⟩
private theorem exists_2160 : ∃ q : ℕ, Good 2160 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2160 * (5 + 1) - 1)
    rw [show 2160 * (5 + 1) - 1 = 12959 by norm_num]
    exact prime_12959⟩
private theorem exists_2161 : ∃ q : ℕ, Good 2161 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2161 * (11 + 1) - 1)
    rw [show 2161 * (11 + 1) - 1 = 25931 by norm_num]
    exact prime_25931⟩
private theorem exists_2162 : ∃ q : ℕ, Good 2162 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2162 * (3 + 1) - 1)
    rw [show 2162 * (3 + 1) - 1 = 8647 by norm_num]
    exact prime_8647⟩
private theorem exists_2163 : ∃ q : ℕ, Good 2163 q :=
  ⟨17, prime_17, by
    change Nat.Prime (2163 * (17 + 1) - 1)
    rw [show 2163 * (17 + 1) - 1 = 38933 by norm_num]
    exact prime_38933⟩
private theorem exists_2164 : ∃ q : ℕ, Good 2164 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2164 * (2 + 1) - 1)
    rw [show 2164 * (2 + 1) - 1 = 6491 by norm_num]
    exact prime_6491⟩
private theorem exists_2165 : ∃ q : ℕ, Good 2165 q :=
  ⟨47, prime_47, by
    change Nat.Prime (2165 * (47 + 1) - 1)
    rw [show 2165 * (47 + 1) - 1 = 103919 by norm_num]
    exact prime_103919⟩
private theorem exists_2166 : ∃ q : ℕ, Good 2166 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2166 * (3 + 1) - 1)
    rw [show 2166 * (3 + 1) - 1 = 8663 by norm_num]
    exact prime_8663⟩
private theorem exists_2167 : ∃ q : ℕ, Good 2167 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2167 * (5 + 1) - 1)
    rw [show 2167 * (5 + 1) - 1 = 13001 by norm_num]
    exact prime_13001⟩
private theorem exists_2168 : ∃ q : ℕ, Good 2168 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2168 * (5 + 1) - 1)
    rw [show 2168 * (5 + 1) - 1 = 13007 by norm_num]
    exact prime_13007⟩
private theorem exists_2169 : ∃ q : ℕ, Good 2169 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2169 * (7 + 1) - 1)
    rw [show 2169 * (7 + 1) - 1 = 17351 by norm_num]
    exact prime_17351⟩
private theorem exists_2170 : ∃ q : ℕ, Good 2170 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2170 * (7 + 1) - 1)
    rw [show 2170 * (7 + 1) - 1 = 17359 by norm_num]
    exact prime_17359⟩
private theorem exists_2171 : ∃ q : ℕ, Good 2171 q :=
  ⟨23, prime_23, by
    change Nat.Prime (2171 * (23 + 1) - 1)
    rw [show 2171 * (23 + 1) - 1 = 52103 by norm_num]
    exact prime_52103⟩
private theorem exists_2172 : ∃ q : ℕ, Good 2172 q :=
  ⟨23, prime_23, by
    change Nat.Prime (2172 * (23 + 1) - 1)
    rw [show 2172 * (23 + 1) - 1 = 52127 by norm_num]
    exact prime_52127⟩
private theorem exists_2173 : ∃ q : ℕ, Good 2173 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2173 * (5 + 1) - 1)
    rw [show 2173 * (5 + 1) - 1 = 13037 by norm_num]
    exact prime_13037⟩
private theorem exists_2174 : ∃ q : ℕ, Good 2174 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2174 * (2 + 1) - 1)
    rw [show 2174 * (2 + 1) - 1 = 6521 by norm_num]
    exact prime_6521⟩
private theorem exists_2175 : ∃ q : ℕ, Good 2175 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2175 * (3 + 1) - 1)
    rw [show 2175 * (3 + 1) - 1 = 8699 by norm_num]
    exact prime_8699⟩
private theorem exists_2176 : ∃ q : ℕ, Good 2176 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2176 * (11 + 1) - 1)
    rw [show 2176 * (11 + 1) - 1 = 26111 by norm_num]
    exact prime_26111⟩
private theorem exists_2177 : ∃ q : ℕ, Good 2177 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2177 * (3 + 1) - 1)
    rw [show 2177 * (3 + 1) - 1 = 8707 by norm_num]
    exact prime_8707⟩
private theorem exists_2178 : ∃ q : ℕ, Good 2178 q :=
  ⟨13, prime_13, by
    change Nat.Prime (2178 * (13 + 1) - 1)
    rw [show 2178 * (13 + 1) - 1 = 30491 by norm_num]
    exact prime_30491⟩
private theorem exists_2179 : ∃ q : ℕ, Good 2179 q :=
  ⟨7, prime_7, by
    change Nat.Prime (2179 * (7 + 1) - 1)
    rw [show 2179 * (7 + 1) - 1 = 17431 by norm_num]
    exact prime_17431⟩
private theorem exists_2180 : ∃ q : ℕ, Good 2180 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2180 * (3 + 1) - 1)
    rw [show 2180 * (3 + 1) - 1 = 8719 by norm_num]
    exact prime_8719⟩
private theorem exists_2181 : ∃ q : ℕ, Good 2181 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2181 * (11 + 1) - 1)
    rw [show 2181 * (11 + 1) - 1 = 26171 by norm_num]
    exact prime_26171⟩
private theorem exists_2182 : ∃ q : ℕ, Good 2182 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2182 * (11 + 1) - 1)
    rw [show 2182 * (11 + 1) - 1 = 26183 by norm_num]
    exact prime_26183⟩
private theorem exists_2183 : ∃ q : ℕ, Good 2183 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2183 * (3 + 1) - 1)
    rw [show 2183 * (3 + 1) - 1 = 8731 by norm_num]
    exact prime_8731⟩
private theorem exists_2184 : ∃ q : ℕ, Good 2184 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2184 * (2 + 1) - 1)
    rw [show 2184 * (2 + 1) - 1 = 6551 by norm_num]
    exact prime_6551⟩
private theorem exists_2185 : ∃ q : ℕ, Good 2185 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2185 * (5 + 1) - 1)
    rw [show 2185 * (5 + 1) - 1 = 13109 by norm_num]
    exact prime_13109⟩
private theorem exists_2186 : ∃ q : ℕ, Good 2186 q :=
  ⟨29, prime_29, by
    change Nat.Prime (2186 * (29 + 1) - 1)
    rw [show 2186 * (29 + 1) - 1 = 65579 by norm_num]
    exact prime_65579⟩
private theorem exists_2187 : ∃ q : ℕ, Good 2187 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2187 * (3 + 1) - 1)
    rw [show 2187 * (3 + 1) - 1 = 8747 by norm_num]
    exact prime_8747⟩
private theorem exists_2188 : ∃ q : ℕ, Good 2188 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2188 * (2 + 1) - 1)
    rw [show 2188 * (2 + 1) - 1 = 6563 by norm_num]
    exact prime_6563⟩
private theorem exists_2189 : ∃ q : ℕ, Good 2189 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2189 * (11 + 1) - 1)
    rw [show 2189 * (11 + 1) - 1 = 26267 by norm_num]
    exact prime_26267⟩
private theorem exists_2190 : ∃ q : ℕ, Good 2190 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2190 * (2 + 1) - 1)
    rw [show 2190 * (2 + 1) - 1 = 6569 by norm_num]
    exact prime_6569⟩
private theorem exists_2191 : ∃ q : ℕ, Good 2191 q :=
  ⟨23, prime_23, by
    change Nat.Prime (2191 * (23 + 1) - 1)
    rw [show 2191 * (23 + 1) - 1 = 52583 by norm_num]
    exact prime_52583⟩
private theorem exists_2192 : ∃ q : ℕ, Good 2192 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2192 * (5 + 1) - 1)
    rw [show 2192 * (5 + 1) - 1 = 13151 by norm_num]
    exact prime_13151⟩
private theorem exists_2193 : ∃ q : ℕ, Good 2193 q :=
  ⟨23, prime_23, by
    change Nat.Prime (2193 * (23 + 1) - 1)
    rw [show 2193 * (23 + 1) - 1 = 52631 by norm_num]
    exact prime_52631⟩
private theorem exists_2194 : ∃ q : ℕ, Good 2194 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2194 * (2 + 1) - 1)
    rw [show 2194 * (2 + 1) - 1 = 6581 by norm_num]
    exact prime_6581⟩
private theorem exists_2195 : ∃ q : ℕ, Good 2195 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2195 * (3 + 1) - 1)
    rw [show 2195 * (3 + 1) - 1 = 8779 by norm_num]
    exact prime_8779⟩
private theorem exists_2196 : ∃ q : ℕ, Good 2196 q :=
  ⟨3, prime_3, by
    change Nat.Prime (2196 * (3 + 1) - 1)
    rw [show 2196 * (3 + 1) - 1 = 8783 by norm_num]
    exact prime_8783⟩
private theorem exists_2197 : ∃ q : ℕ, Good 2197 q :=
  ⟨13, prime_13, by
    change Nat.Prime (2197 * (13 + 1) - 1)
    rw [show 2197 * (13 + 1) - 1 = 30757 by norm_num]
    exact prime_30757⟩
private theorem exists_2198 : ∃ q : ℕ, Good 2198 q :=
  ⟨5, prime_5, by
    change Nat.Prime (2198 * (5 + 1) - 1)
    rw [show 2198 * (5 + 1) - 1 = 13187 by norm_num]
    exact prime_13187⟩
private theorem exists_2199 : ∃ q : ℕ, Good 2199 q :=
  ⟨11, prime_11, by
    change Nat.Prime (2199 * (11 + 1) - 1)
    rw [show 2199 * (11 + 1) - 1 = 26387 by norm_num]
    exact prime_26387⟩
private theorem exists_2200 : ∃ q : ℕ, Good 2200 q :=
  ⟨2, prime_2, by
    change Nat.Prime (2200 * (2 + 1) - 1)
    rw [show 2200 * (2 + 1) - 1 = 6599 by norm_num]
    exact prime_6599⟩

private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2001
  · exact exists_2002
  · exact exists_2003
  · exact exists_2004
  · exact exists_2005
  · exact exists_2006
  · exact exists_2007
  · exact exists_2008
  · exact exists_2009
  · exact exists_2010
  · exact exists_2011
  · exact exists_2012
  · exact exists_2013
  · exact exists_2014
  · exact exists_2015
  · exact exists_2016
  · exact exists_2017
  · exact exists_2018
  · exact exists_2019
  · exact exists_2020
private theorem exists_block_2021_2040 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2040) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
  · exact exists_2026
  · exact exists_2027
  · exact exists_2028
  · exact exists_2029
  · exact exists_2030
  · exact exists_2031
  · exact exists_2032
  · exact exists_2033
  · exact exists_2034
  · exact exists_2035
  · exact exists_2036
  · exact exists_2037
  · exact exists_2038
  · exact exists_2039
  · exact exists_2040
private theorem exists_block_2041_2060 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2060) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
private theorem exists_block_2061_2080 (n : ℕ) (hlo : 2061 ≤ n) (hhi : n ≤ 2080) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073
  · exact exists_2074
  · exact exists_2075
  · exact exists_2076
  · exact exists_2077
  · exact exists_2078
  · exact exists_2079
  · exact exists_2080
private theorem exists_block_2081_2100 (n : ℕ) (hlo : 2081 ≤ n) (hhi : n ≤ 2100) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
  · exact exists_2097
  · exact exists_2098
  · exact exists_2099
  · exact exists_2100
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
  · exact exists_2105
  · exact exists_2106
  · exact exists_2107
  · exact exists_2108
  · exact exists_2109
  · exact exists_2110
  · exact exists_2111
  · exact exists_2112
  · exact exists_2113
  · exact exists_2114
  · exact exists_2115
  · exact exists_2116
  · exact exists_2117
  · exact exists_2118
  · exact exists_2119
  · exact exists_2120
private theorem exists_block_2121_2140 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2140) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128
  · exact exists_2129
  · exact exists_2130
  · exact exists_2131
  · exact exists_2132
  · exact exists_2133
  · exact exists_2134
  · exact exists_2135
  · exact exists_2136
  · exact exists_2137
  · exact exists_2138
  · exact exists_2139
  · exact exists_2140
private theorem exists_block_2141_2160 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2160) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
  · exact exists_2145
  · exact exists_2146
  · exact exists_2147
  · exact exists_2148
  · exact exists_2149
  · exact exists_2150
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154
  · exact exists_2155
  · exact exists_2156
  · exact exists_2157
  · exact exists_2158
  · exact exists_2159
  · exact exists_2160
private theorem exists_block_2161_2180 (n : ℕ) (hlo : 2161 ≤ n) (hhi : n ≤ 2180) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2161
  · exact exists_2162
  · exact exists_2163
  · exact exists_2164
  · exact exists_2165
  · exact exists_2166
  · exact exists_2167
  · exact exists_2168
  · exact exists_2169
  · exact exists_2170
  · exact exists_2171
  · exact exists_2172
  · exact exists_2173
  · exact exists_2174
  · exact exists_2175
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
private theorem exists_block_2181_2200 (n : ℕ) (hlo : 2181 ≤ n) (hhi : n ≤ 2200) :
    ∃ q : ℕ, Good n q := by
  interval_cases n
  · exact exists_2181
  · exact exists_2182
  · exact exists_2183
  · exact exists_2184
  · exact exists_2185
  · exact exists_2186
  · exact exists_2187
  · exact exists_2188
  · exact exists_2189
  · exact exists_2190
  · exact exists_2191
  · exact exists_2192
  · exact exists_2193
  · exact exists_2194
  · exact exists_2195
  · exact exists_2196
  · exact exists_2197
  · exact exists_2198
  · exact exists_2199
  · exact exists_2200

private theorem exists_of_range {n : ℕ} (hn : 2000 < n) (hN : n ≤ 2200) :
    ∃ q : ℕ, Good n q := by
  have hlo : 2001 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 2200 := hN
  rcases Nat.lt_or_ge n 2021 with hcut2021 | hcut2021
  · exact exists_block_2001_2020 n hlo (Nat.lt_succ_iff.mp hcut2021)
  rcases Nat.lt_or_ge n 2041 with hcut2041 | hcut2041
  · exact exists_block_2021_2040 n hcut2021 (Nat.lt_succ_iff.mp hcut2041)
  rcases Nat.lt_or_ge n 2061 with hcut2061 | hcut2061
  · exact exists_block_2041_2060 n hcut2041 (Nat.lt_succ_iff.mp hcut2061)
  rcases Nat.lt_or_ge n 2081 with hcut2081 | hcut2081
  · exact exists_block_2061_2080 n hcut2061 (Nat.lt_succ_iff.mp hcut2081)
  rcases Nat.lt_or_ge n 2101 with hcut2101 | hcut2101
  · exact exists_block_2081_2100 n hcut2081 (Nat.lt_succ_iff.mp hcut2101)
  rcases Nat.lt_or_ge n 2121 with hcut2121 | hcut2121
  · exact exists_block_2101_2120 n hcut2101 (Nat.lt_succ_iff.mp hcut2121)
  rcases Nat.lt_or_ge n 2141 with hcut2141 | hcut2141
  · exact exists_block_2121_2140 n hcut2121 (Nat.lt_succ_iff.mp hcut2141)
  rcases Nat.lt_or_ge n 2161 with hcut2161 | hcut2161
  · exact exists_block_2141_2160 n hcut2141 (Nat.lt_succ_iff.mp hcut2161)
  rcases Nat.lt_or_ge n 2181 with hcut2181 | hcut2181
  · exact exists_block_2161_2180 n hcut2161 (Nat.lt_succ_iff.mp hcut2181)
  exact exists_block_2181_2200 n hcut2181 hhi

/-- A prime q with n * (q + 1) - 1 prime exists for every n in (2000, 2200]. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n → n ≤ 2200 → ∃ q : ℕ, Good n q

/-- A prime q with n * (q + 1) - 1 prime exists for every n > 2200. -/
def H2 : Prop := ∀ n : ℕ, 2200 < n → ∃ q : ℕ, Good n q

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range hn hN

theorem main : H1 → H2 → OMA.R_oeis_a060324_R1.H2 := by
  intro h1 h2 n hn
  rcases le_or_gt n 2200 with hN | hN
  · exact h1 n hn hN
  · exact h2 n hN

end OMA.R_oeis_a060324_R1_H2_R1
