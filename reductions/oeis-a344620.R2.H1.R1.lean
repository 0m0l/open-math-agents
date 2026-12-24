import OMAReductions.R_oeis_a344620_R2
import Mathlib

/-
  Explicit witnesses for primes p with 829 ≤ p ≤ 1429 of H1 of oeis-a344620.R2; composite p are contradictory.
  The leftover is the same statement for primes p > 1429.
-/

namespace OMA.R_oeis_a344620_R2_H1_R1

private theorem jacobi_eq_one_of_sq {p r : ℕ} (x : ℕ) (hp : p.Prime) (hx : x ^ 2 % p = r % p) (hr : r % p ≠ 0) :
    jacobiSym (r : ℕ) p = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hnz : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hr (Nat.mod_eq_zero_of_dvd h)
  rw [legendreSym.eq_one_iff' p hnz]
  refine ⟨x, ?_⟩
  rw [← sq]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hx.symm

private theorem exists_829 (hp : Nat.Prime 829) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 829 ∧ jacobiSym (2 * a : ℕ) 829 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 829 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 829 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 400 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 191 hp (by norm_num) (by norm_num)⟩
private theorem exists_830 (hp : Nat.Prime 830) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 830 ∧ jacobiSym (2 * a : ℕ) 830 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 830 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 830 = 1 :=
  absurd hp (by norm_num)
private theorem exists_831 (hp : Nat.Prime 831) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 831 ∧ jacobiSym (2 * a : ℕ) 831 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 831 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 831 = 1 :=
  absurd hp (by norm_num)
private theorem exists_832 (hp : Nat.Prime 832) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 832 ∧ jacobiSym (2 * a : ℕ) 832 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 832 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 832 = 1 :=
  absurd hp (by norm_num)
private theorem exists_833 (hp : Nat.Prime 833) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 833 ∧ jacobiSym (2 * a : ℕ) 833 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 833 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 833 = 1 :=
  absurd hp (by norm_num)
private theorem exists_834 (hp : Nat.Prime 834) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 834 ∧ jacobiSym (2 * a : ℕ) 834 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 834 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 834 = 1 :=
  absurd hp (by norm_num)
private theorem exists_835 (hp : Nat.Prime 835) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 835 ∧ jacobiSym (2 * a : ℕ) 835 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 835 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 835 = 1 :=
  absurd hp (by norm_num)
private theorem exists_836 (hp : Nat.Prime 836) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 836 ∧ jacobiSym (2 * a : ℕ) 836 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 836 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 836 = 1 :=
  absurd hp (by norm_num)
private theorem exists_837 (hp : Nat.Prime 837) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 837 ∧ jacobiSym (2 * a : ℕ) 837 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 837 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 837 = 1 :=
  absurd hp (by norm_num)
private theorem exists_838 (hp : Nat.Prime 838) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 838 ∧ jacobiSym (2 * a : ℕ) 838 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 838 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 838 = 1 :=
  absurd hp (by norm_num)
private theorem exists_839 (hp : Nat.Prime 839) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 839 ∧ jacobiSym (2 * a : ℕ) 839 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 839 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 839 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 41 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 156 hp (by norm_num) (by norm_num)⟩
private theorem exists_840 (hp : Nat.Prime 840) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 840 ∧ jacobiSym (2 * a : ℕ) 840 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 840 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 840 = 1 :=
  absurd hp (by norm_num)
private theorem exists_841 (hp : Nat.Prime 841) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 841 ∧ jacobiSym (2 * a : ℕ) 841 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 841 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 841 = 1 :=
  absurd hp (by norm_num)
private theorem exists_842 (hp : Nat.Prime 842) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 842 ∧ jacobiSym (2 * a : ℕ) 842 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 842 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 842 = 1 :=
  absurd hp (by norm_num)
private theorem exists_843 (hp : Nat.Prime 843) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 843 ∧ jacobiSym (2 * a : ℕ) 843 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 843 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 843 = 1 :=
  absurd hp (by norm_num)
private theorem exists_844 (hp : Nat.Prime 844) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 844 ∧ jacobiSym (2 * a : ℕ) 844 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 844 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 844 = 1 :=
  absurd hp (by norm_num)
private theorem exists_845 (hp : Nat.Prime 845) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 845 ∧ jacobiSym (2 * a : ℕ) 845 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 845 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 845 = 1 :=
  absurd hp (by norm_num)
private theorem exists_846 (hp : Nat.Prime 846) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 846 ∧ jacobiSym (2 * a : ℕ) 846 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 846 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 846 = 1 :=
  absurd hp (by norm_num)
private theorem exists_847 (hp : Nat.Prime 847) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 847 ∧ jacobiSym (2 * a : ℕ) 847 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 847 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 847 = 1 :=
  absurd hp (by norm_num)
private theorem exists_848 (hp : Nat.Prime 848) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 848 ∧ jacobiSym (2 * a : ℕ) 848 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 848 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 848 = 1 :=
  absurd hp (by norm_num)
private theorem exists_849 (hp : Nat.Prime 849) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 849 ∧ jacobiSym (2 * a : ℕ) 849 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 849 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 849 = 1 :=
  absurd hp (by norm_num)
private theorem exists_850 (hp : Nat.Prime 850) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 850 ∧ jacobiSym (2 * a : ℕ) 850 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 850 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 850 = 1 :=
  absurd hp (by norm_num)
private theorem exists_851 (hp : Nat.Prime 851) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 851 ∧ jacobiSym (2 * a : ℕ) 851 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 851 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 851 = 1 :=
  absurd hp (by norm_num)
private theorem exists_852 (hp : Nat.Prime 852) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 852 ∧ jacobiSym (2 * a : ℕ) 852 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 852 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 852 = 1 :=
  absurd hp (by norm_num)
private theorem exists_853 (hp : Nat.Prime 853) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 853 ∧ jacobiSym (2 * a : ℕ) 853 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 853 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 853 = 1 :=
  ⟨24, by norm_num, by norm_num, jacobi_eq_one_of_sq 305 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 108 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 56 hp (by norm_num) (by norm_num)⟩
private theorem exists_854 (hp : Nat.Prime 854) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 854 ∧ jacobiSym (2 * a : ℕ) 854 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 854 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 854 = 1 :=
  absurd hp (by norm_num)
private theorem exists_855 (hp : Nat.Prime 855) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 855 ∧ jacobiSym (2 * a : ℕ) 855 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 855 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 855 = 1 :=
  absurd hp (by norm_num)
private theorem exists_856 (hp : Nat.Prime 856) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 856 ∧ jacobiSym (2 * a : ℕ) 856 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 856 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 856 = 1 :=
  absurd hp (by norm_num)
private theorem exists_857 (hp : Nat.Prime 857) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 857 ∧ jacobiSym (2 * a : ℕ) 857 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 857 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 857 = 1 :=
  ⟨13, by norm_num, by norm_num, jacobi_eq_one_of_sq 413 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 144 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 141 hp (by norm_num) (by norm_num)⟩
private theorem exists_858 (hp : Nat.Prime 858) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 858 ∧ jacobiSym (2 * a : ℕ) 858 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 858 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 858 = 1 :=
  absurd hp (by norm_num)
private theorem exists_859 (hp : Nat.Prime 859) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 859 ∧ jacobiSym (2 * a : ℕ) 859 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 859 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 859 = 1 :=
  ⟨8, by norm_num, by norm_num, jacobi_eq_one_of_sq 4 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 128 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 299 hp (by norm_num) (by norm_num)⟩
private theorem exists_860 (hp : Nat.Prime 860) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 860 ∧ jacobiSym (2 * a : ℕ) 860 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 860 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 860 = 1 :=
  absurd hp (by norm_num)
private theorem exists_861 (hp : Nat.Prime 861) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 861 ∧ jacobiSym (2 * a : ℕ) 861 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 861 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 861 = 1 :=
  absurd hp (by norm_num)
private theorem exists_862 (hp : Nat.Prime 862) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 862 ∧ jacobiSym (2 * a : ℕ) 862 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 862 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 862 = 1 :=
  absurd hp (by norm_num)
private theorem exists_863 (hp : Nat.Prime 863) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 863 ∧ jacobiSym (2 * a : ℕ) 863 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 863 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 863 = 1 :=
  ⟨6, by norm_num, by norm_num, jacobi_eq_one_of_sq 51 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 335 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 30 hp (by norm_num) (by norm_num)⟩
private theorem exists_864 (hp : Nat.Prime 864) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 864 ∧ jacobiSym (2 * a : ℕ) 864 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 864 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 864 = 1 :=
  absurd hp (by norm_num)
private theorem exists_865 (hp : Nat.Prime 865) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 865 ∧ jacobiSym (2 * a : ℕ) 865 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 865 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 865 = 1 :=
  absurd hp (by norm_num)
private theorem exists_866 (hp : Nat.Prime 866) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 866 ∧ jacobiSym (2 * a : ℕ) 866 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 866 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 866 = 1 :=
  absurd hp (by norm_num)
private theorem exists_867 (hp : Nat.Prime 867) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 867 ∧ jacobiSym (2 * a : ℕ) 867 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 867 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 867 = 1 :=
  absurd hp (by norm_num)
private theorem exists_868 (hp : Nat.Prime 868) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 868 ∧ jacobiSym (2 * a : ℕ) 868 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 868 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 868 = 1 :=
  absurd hp (by norm_num)
private theorem exists_869 (hp : Nat.Prime 869) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 869 ∧ jacobiSym (2 * a : ℕ) 869 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 869 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 869 = 1 :=
  absurd hp (by norm_num)
private theorem exists_870 (hp : Nat.Prime 870) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 870 ∧ jacobiSym (2 * a : ℕ) 870 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 870 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 870 = 1 :=
  absurd hp (by norm_num)
private theorem exists_871 (hp : Nat.Prime 871) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 871 ∧ jacobiSym (2 * a : ℕ) 871 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 871 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 871 = 1 :=
  absurd hp (by norm_num)
private theorem exists_872 (hp : Nat.Prime 872) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 872 ∧ jacobiSym (2 * a : ℕ) 872 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 872 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 872 = 1 :=
  absurd hp (by norm_num)
private theorem exists_873 (hp : Nat.Prime 873) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 873 ∧ jacobiSym (2 * a : ℕ) 873 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 873 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 873 = 1 :=
  absurd hp (by norm_num)
private theorem exists_874 (hp : Nat.Prime 874) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 874 ∧ jacobiSym (2 * a : ℕ) 874 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 874 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 874 = 1 :=
  absurd hp (by norm_num)
private theorem exists_875 (hp : Nat.Prime 875) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 875 ∧ jacobiSym (2 * a : ℕ) 875 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 875 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 875 = 1 :=
  absurd hp (by norm_num)
private theorem exists_876 (hp : Nat.Prime 876) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 876 ∧ jacobiSym (2 * a : ℕ) 876 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 876 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 876 = 1 :=
  absurd hp (by norm_num)
private theorem exists_877 (hp : Nat.Prime 877) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 877 ∧ jacobiSym (2 * a : ℕ) 877 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 877 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 877 = 1 :=
  ⟨8, by norm_num, by norm_num, jacobi_eq_one_of_sq 4 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 305 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 265 hp (by norm_num) (by norm_num)⟩
private theorem exists_878 (hp : Nat.Prime 878) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 878 ∧ jacobiSym (2 * a : ℕ) 878 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 878 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 878 = 1 :=
  absurd hp (by norm_num)
private theorem exists_879 (hp : Nat.Prime 879) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 879 ∧ jacobiSym (2 * a : ℕ) 879 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 879 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 879 = 1 :=
  absurd hp (by norm_num)
private theorem exists_880 (hp : Nat.Prime 880) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 880 ∧ jacobiSym (2 * a : ℕ) 880 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 880 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 880 = 1 :=
  absurd hp (by norm_num)
private theorem exists_881 (hp : Nat.Prime 881) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 881 ∧ jacobiSym (2 * a : ℕ) 881 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 881 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 881 = 1 :=
  ⟨9, by norm_num, by norm_num, jacobi_eq_one_of_sq 126 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 31 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 277 hp (by norm_num) (by norm_num)⟩
private theorem exists_882 (hp : Nat.Prime 882) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 882 ∧ jacobiSym (2 * a : ℕ) 882 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 882 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 882 = 1 :=
  absurd hp (by norm_num)
private theorem exists_883 (hp : Nat.Prime 883) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 883 ∧ jacobiSym (2 * a : ℕ) 883 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 883 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 883 = 1 :=
  ⟨19, by norm_num, by norm_num, jacobi_eq_one_of_sq 306 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 362 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 374 hp (by norm_num) (by norm_num)⟩
private theorem exists_884 (hp : Nat.Prime 884) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 884 ∧ jacobiSym (2 * a : ℕ) 884 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 884 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 884 = 1 :=
  absurd hp (by norm_num)
private theorem exists_885 (hp : Nat.Prime 885) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 885 ∧ jacobiSym (2 * a : ℕ) 885 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 885 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 885 = 1 :=
  absurd hp (by norm_num)
private theorem exists_886 (hp : Nat.Prime 886) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 886 ∧ jacobiSym (2 * a : ℕ) 886 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 886 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 886 = 1 :=
  absurd hp (by norm_num)
private theorem exists_887 (hp : Nat.Prime 887) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 887 ∧ jacobiSym (2 * a : ℕ) 887 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 887 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 887 = 1 :=
  ⟨7, by norm_num, by norm_num, jacobi_eq_one_of_sq 333 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 143 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 123 hp (by norm_num) (by norm_num)⟩
private theorem exists_888 (hp : Nat.Prime 888) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 888 ∧ jacobiSym (2 * a : ℕ) 888 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 888 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 888 = 1 :=
  absurd hp (by norm_num)
private theorem exists_889 (hp : Nat.Prime 889) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 889 ∧ jacobiSym (2 * a : ℕ) 889 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 889 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 889 = 1 :=
  absurd hp (by norm_num)
private theorem exists_890 (hp : Nat.Prime 890) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 890 ∧ jacobiSym (2 * a : ℕ) 890 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 890 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 890 = 1 :=
  absurd hp (by norm_num)
private theorem exists_891 (hp : Nat.Prime 891) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 891 ∧ jacobiSym (2 * a : ℕ) 891 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 891 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 891 = 1 :=
  absurd hp (by norm_num)
private theorem exists_892 (hp : Nat.Prime 892) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 892 ∧ jacobiSym (2 * a : ℕ) 892 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 892 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 892 = 1 :=
  absurd hp (by norm_num)
private theorem exists_893 (hp : Nat.Prime 893) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 893 ∧ jacobiSym (2 * a : ℕ) 893 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 893 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 893 = 1 :=
  absurd hp (by norm_num)
private theorem exists_894 (hp : Nat.Prime 894) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 894 ∧ jacobiSym (2 * a : ℕ) 894 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 894 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 894 = 1 :=
  absurd hp (by norm_num)
private theorem exists_895 (hp : Nat.Prime 895) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 895 ∧ jacobiSym (2 * a : ℕ) 895 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 895 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 895 = 1 :=
  absurd hp (by norm_num)
private theorem exists_896 (hp : Nat.Prime 896) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 896 ∧ jacobiSym (2 * a : ℕ) 896 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 896 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 896 = 1 :=
  absurd hp (by norm_num)
private theorem exists_897 (hp : Nat.Prime 897) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 897 ∧ jacobiSym (2 * a : ℕ) 897 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 897 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 897 = 1 :=
  absurd hp (by norm_num)
private theorem exists_898 (hp : Nat.Prime 898) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 898 ∧ jacobiSym (2 * a : ℕ) 898 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 898 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 898 = 1 :=
  absurd hp (by norm_num)
private theorem exists_899 (hp : Nat.Prime 899) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 899 ∧ jacobiSym (2 * a : ℕ) 899 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 899 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 899 = 1 :=
  absurd hp (by norm_num)
private theorem exists_900 (hp : Nat.Prime 900) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 900 ∧ jacobiSym (2 * a : ℕ) 900 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 900 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 900 = 1 :=
  absurd hp (by norm_num)
private theorem exists_901 (hp : Nat.Prime 901) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 901 ∧ jacobiSym (2 * a : ℕ) 901 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 901 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 901 = 1 :=
  absurd hp (by norm_num)
private theorem exists_902 (hp : Nat.Prime 902) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 902 ∧ jacobiSym (2 * a : ℕ) 902 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 902 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 902 = 1 :=
  absurd hp (by norm_num)
private theorem exists_903 (hp : Nat.Prime 903) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 903 ∧ jacobiSym (2 * a : ℕ) 903 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 903 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 903 = 1 :=
  absurd hp (by norm_num)
private theorem exists_904 (hp : Nat.Prime 904) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 904 ∧ jacobiSym (2 * a : ℕ) 904 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 904 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 904 = 1 :=
  absurd hp (by norm_num)
private theorem exists_905 (hp : Nat.Prime 905) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 905 ∧ jacobiSym (2 * a : ℕ) 905 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 905 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 905 = 1 :=
  absurd hp (by norm_num)
private theorem exists_906 (hp : Nat.Prime 906) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 906 ∧ jacobiSym (2 * a : ℕ) 906 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 906 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 906 = 1 :=
  absurd hp (by norm_num)
private theorem exists_907 (hp : Nat.Prime 907) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 907 ∧ jacobiSym (2 * a : ℕ) 907 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 907 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 907 = 1 :=
  ⟨29, by norm_num, by norm_num, jacobi_eq_one_of_sq 128 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 284 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 237 hp (by norm_num) (by norm_num)⟩
private theorem exists_908 (hp : Nat.Prime 908) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 908 ∧ jacobiSym (2 * a : ℕ) 908 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 908 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 908 = 1 :=
  absurd hp (by norm_num)
private theorem exists_909 (hp : Nat.Prime 909) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 909 ∧ jacobiSym (2 * a : ℕ) 909 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 909 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 909 = 1 :=
  absurd hp (by norm_num)
private theorem exists_910 (hp : Nat.Prime 910) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 910 ∧ jacobiSym (2 * a : ℕ) 910 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 910 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 910 = 1 :=
  absurd hp (by norm_num)
private theorem exists_911 (hp : Nat.Prime 911) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 911 ∧ jacobiSym (2 * a : ℕ) 911 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 911 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 911 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 318 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 135 hp (by norm_num) (by norm_num)⟩
private theorem exists_912 (hp : Nat.Prime 912) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 912 ∧ jacobiSym (2 * a : ℕ) 912 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 912 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 912 = 1 :=
  absurd hp (by norm_num)
private theorem exists_913 (hp : Nat.Prime 913) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 913 ∧ jacobiSym (2 * a : ℕ) 913 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 913 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 913 = 1 :=
  absurd hp (by norm_num)
private theorem exists_914 (hp : Nat.Prime 914) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 914 ∧ jacobiSym (2 * a : ℕ) 914 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 914 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 914 = 1 :=
  absurd hp (by norm_num)
private theorem exists_915 (hp : Nat.Prime 915) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 915 ∧ jacobiSym (2 * a : ℕ) 915 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 915 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 915 = 1 :=
  absurd hp (by norm_num)
private theorem exists_916 (hp : Nat.Prime 916) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 916 ∧ jacobiSym (2 * a : ℕ) 916 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 916 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 916 = 1 :=
  absurd hp (by norm_num)
private theorem exists_917 (hp : Nat.Prime 917) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 917 ∧ jacobiSym (2 * a : ℕ) 917 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 917 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 917 = 1 :=
  absurd hp (by norm_num)
private theorem exists_918 (hp : Nat.Prime 918) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 918 ∧ jacobiSym (2 * a : ℕ) 918 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 918 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 918 = 1 :=
  absurd hp (by norm_num)
private theorem exists_919 (hp : Nat.Prime 919) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 919 ∧ jacobiSym (2 * a : ℕ) 919 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 919 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 919 = 1 :=
  ⟨13, by norm_num, by norm_num, jacobi_eq_one_of_sq 96 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 62 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 33 hp (by norm_num) (by norm_num)⟩
private theorem exists_920 (hp : Nat.Prime 920) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 920 ∧ jacobiSym (2 * a : ℕ) 920 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 920 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 920 = 1 :=
  absurd hp (by norm_num)
private theorem exists_921 (hp : Nat.Prime 921) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 921 ∧ jacobiSym (2 * a : ℕ) 921 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 921 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 921 = 1 :=
  absurd hp (by norm_num)
private theorem exists_922 (hp : Nat.Prime 922) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 922 ∧ jacobiSym (2 * a : ℕ) 922 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 922 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 922 = 1 :=
  absurd hp (by norm_num)
private theorem exists_923 (hp : Nat.Prime 923) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 923 ∧ jacobiSym (2 * a : ℕ) 923 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 923 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 923 = 1 :=
  absurd hp (by norm_num)
private theorem exists_924 (hp : Nat.Prime 924) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 924 ∧ jacobiSym (2 * a : ℕ) 924 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 924 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 924 = 1 :=
  absurd hp (by norm_num)
private theorem exists_925 (hp : Nat.Prime 925) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 925 ∧ jacobiSym (2 * a : ℕ) 925 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 925 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 925 = 1 :=
  absurd hp (by norm_num)
private theorem exists_926 (hp : Nat.Prime 926) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 926 ∧ jacobiSym (2 * a : ℕ) 926 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 926 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 926 = 1 :=
  absurd hp (by norm_num)
private theorem exists_927 (hp : Nat.Prime 927) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 927 ∧ jacobiSym (2 * a : ℕ) 927 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 927 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 927 = 1 :=
  absurd hp (by norm_num)
private theorem exists_928 (hp : Nat.Prime 928) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 928 ∧ jacobiSym (2 * a : ℕ) 928 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 928 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 928 = 1 :=
  absurd hp (by norm_num)
private theorem exists_929 (hp : Nat.Prime 929) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 929 ∧ jacobiSym (2 * a : ℕ) 929 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 929 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 929 = 1 :=
  ⟨10, by norm_num, by norm_num, jacobi_eq_one_of_sq 122 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 429 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 170 hp (by norm_num) (by norm_num)⟩
private theorem exists_930 (hp : Nat.Prime 930) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 930 ∧ jacobiSym (2 * a : ℕ) 930 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 930 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 930 = 1 :=
  absurd hp (by norm_num)
private theorem exists_931 (hp : Nat.Prime 931) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 931 ∧ jacobiSym (2 * a : ℕ) 931 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 931 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 931 = 1 :=
  absurd hp (by norm_num)
private theorem exists_932 (hp : Nat.Prime 932) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 932 ∧ jacobiSym (2 * a : ℕ) 932 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 932 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 932 = 1 :=
  absurd hp (by norm_num)
private theorem exists_933 (hp : Nat.Prime 933) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 933 ∧ jacobiSym (2 * a : ℕ) 933 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 933 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 933 = 1 :=
  absurd hp (by norm_num)
private theorem exists_934 (hp : Nat.Prime 934) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 934 ∧ jacobiSym (2 * a : ℕ) 934 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 934 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 934 = 1 :=
  absurd hp (by norm_num)
private theorem exists_935 (hp : Nat.Prime 935) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 935 ∧ jacobiSym (2 * a : ℕ) 935 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 935 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 935 = 1 :=
  absurd hp (by norm_num)
private theorem exists_936 (hp : Nat.Prime 936) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 936 ∧ jacobiSym (2 * a : ℕ) 936 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 936 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 936 = 1 :=
  absurd hp (by norm_num)
private theorem exists_937 (hp : Nat.Prime 937) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 937 ∧ jacobiSym (2 * a : ℕ) 937 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 937 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 937 = 1 :=
  ⟨6, by norm_num, by norm_num, jacobi_eq_one_of_sq 150 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 413 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 258 hp (by norm_num) (by norm_num)⟩
private theorem exists_938 (hp : Nat.Prime 938) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 938 ∧ jacobiSym (2 * a : ℕ) 938 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 938 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 938 = 1 :=
  absurd hp (by norm_num)
private theorem exists_939 (hp : Nat.Prime 939) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 939 ∧ jacobiSym (2 * a : ℕ) 939 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 939 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 939 = 1 :=
  absurd hp (by norm_num)
private theorem exists_940 (hp : Nat.Prime 940) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 940 ∧ jacobiSym (2 * a : ℕ) 940 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 940 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 940 = 1 :=
  absurd hp (by norm_num)
private theorem exists_941 (hp : Nat.Prime 941) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 941 ∧ jacobiSym (2 * a : ℕ) 941 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 941 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 941 = 1 :=
  ⟨11, by norm_num, by norm_num, jacobi_eq_one_of_sq 415 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 141 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 278 hp (by norm_num) (by norm_num)⟩
private theorem exists_942 (hp : Nat.Prime 942) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 942 ∧ jacobiSym (2 * a : ℕ) 942 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 942 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 942 = 1 :=
  absurd hp (by norm_num)
private theorem exists_943 (hp : Nat.Prime 943) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 943 ∧ jacobiSym (2 * a : ℕ) 943 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 943 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 943 = 1 :=
  absurd hp (by norm_num)
private theorem exists_944 (hp : Nat.Prime 944) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 944 ∧ jacobiSym (2 * a : ℕ) 944 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 944 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 944 = 1 :=
  absurd hp (by norm_num)
private theorem exists_945 (hp : Nat.Prime 945) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 945 ∧ jacobiSym (2 * a : ℕ) 945 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 945 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 945 = 1 :=
  absurd hp (by norm_num)
private theorem exists_946 (hp : Nat.Prime 946) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 946 ∧ jacobiSym (2 * a : ℕ) 946 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 946 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 946 = 1 :=
  absurd hp (by norm_num)
private theorem exists_947 (hp : Nat.Prime 947) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 947 ∧ jacobiSym (2 * a : ℕ) 947 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 947 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 947 = 1 :=
  ⟨11, by norm_num, by norm_num, jacobi_eq_one_of_sq 277 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 254 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 372 hp (by norm_num) (by norm_num)⟩
private theorem exists_948 (hp : Nat.Prime 948) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 948 ∧ jacobiSym (2 * a : ℕ) 948 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 948 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 948 = 1 :=
  absurd hp (by norm_num)
private theorem exists_949 (hp : Nat.Prime 949) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 949 ∧ jacobiSym (2 * a : ℕ) 949 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 949 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 949 = 1 :=
  absurd hp (by norm_num)
private theorem exists_950 (hp : Nat.Prime 950) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 950 ∧ jacobiSym (2 * a : ℕ) 950 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 950 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 950 = 1 :=
  absurd hp (by norm_num)
private theorem exists_951 (hp : Nat.Prime 951) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 951 ∧ jacobiSym (2 * a : ℕ) 951 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 951 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 951 = 1 :=
  absurd hp (by norm_num)
private theorem exists_952 (hp : Nat.Prime 952) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 952 ∧ jacobiSym (2 * a : ℕ) 952 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 952 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 952 = 1 :=
  absurd hp (by norm_num)
private theorem exists_953 (hp : Nat.Prime 953) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 953 ∧ jacobiSym (2 * a : ℕ) 953 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 953 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 953 = 1 :=
  ⟨4, by norm_num, by norm_num, jacobi_eq_one_of_sq 31 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 341 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 247 hp (by norm_num) (by norm_num)⟩
private theorem exists_954 (hp : Nat.Prime 954) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 954 ∧ jacobiSym (2 * a : ℕ) 954 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 954 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 954 = 1 :=
  absurd hp (by norm_num)
private theorem exists_955 (hp : Nat.Prime 955) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 955 ∧ jacobiSym (2 * a : ℕ) 955 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 955 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 955 = 1 :=
  absurd hp (by norm_num)
private theorem exists_956 (hp : Nat.Prime 956) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 956 ∧ jacobiSym (2 * a : ℕ) 956 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 956 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 956 = 1 :=
  absurd hp (by norm_num)
private theorem exists_957 (hp : Nat.Prime 957) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 957 ∧ jacobiSym (2 * a : ℕ) 957 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 957 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 957 = 1 :=
  absurd hp (by norm_num)
private theorem exists_958 (hp : Nat.Prime 958) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 958 ∧ jacobiSym (2 * a : ℕ) 958 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 958 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 958 = 1 :=
  absurd hp (by norm_num)
private theorem exists_959 (hp : Nat.Prime 959) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 959 ∧ jacobiSym (2 * a : ℕ) 959 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 959 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 959 = 1 :=
  absurd hp (by norm_num)
private theorem exists_960 (hp : Nat.Prime 960) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 960 ∧ jacobiSym (2 * a : ℕ) 960 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 960 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 960 = 1 :=
  absurd hp (by norm_num)
private theorem exists_961 (hp : Nat.Prime 961) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 961 ∧ jacobiSym (2 * a : ℕ) 961 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 961 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 961 = 1 :=
  absurd hp (by norm_num)
private theorem exists_962 (hp : Nat.Prime 962) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 962 ∧ jacobiSym (2 * a : ℕ) 962 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 962 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 962 = 1 :=
  absurd hp (by norm_num)
private theorem exists_963 (hp : Nat.Prime 963) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 963 ∧ jacobiSym (2 * a : ℕ) 963 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 963 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 963 = 1 :=
  absurd hp (by norm_num)
private theorem exists_964 (hp : Nat.Prime 964) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 964 ∧ jacobiSym (2 * a : ℕ) 964 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 964 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 964 = 1 :=
  absurd hp (by norm_num)
private theorem exists_965 (hp : Nat.Prime 965) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 965 ∧ jacobiSym (2 * a : ℕ) 965 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 965 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 965 = 1 :=
  absurd hp (by norm_num)
private theorem exists_966 (hp : Nat.Prime 966) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 966 ∧ jacobiSym (2 * a : ℕ) 966 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 966 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 966 = 1 :=
  absurd hp (by norm_num)
private theorem exists_967 (hp : Nat.Prime 967) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 967 ∧ jacobiSym (2 * a : ℕ) 967 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 967 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 967 = 1 :=
  ⟨4, by norm_num, by norm_num, jacobi_eq_one_of_sq 88 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 54 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 364 hp (by norm_num) (by norm_num)⟩
private theorem exists_968 (hp : Nat.Prime 968) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 968 ∧ jacobiSym (2 * a : ℕ) 968 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 968 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 968 = 1 :=
  absurd hp (by norm_num)
private theorem exists_969 (hp : Nat.Prime 969) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 969 ∧ jacobiSym (2 * a : ℕ) 969 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 969 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 969 = 1 :=
  absurd hp (by norm_num)
private theorem exists_970 (hp : Nat.Prime 970) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 970 ∧ jacobiSym (2 * a : ℕ) 970 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 970 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 970 = 1 :=
  absurd hp (by norm_num)
private theorem exists_971 (hp : Nat.Prime 971) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 971 ∧ jacobiSym (2 * a : ℕ) 971 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 971 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 971 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 54 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 347 hp (by norm_num) (by norm_num)⟩
private theorem exists_972 (hp : Nat.Prime 972) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 972 ∧ jacobiSym (2 * a : ℕ) 972 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 972 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 972 = 1 :=
  absurd hp (by norm_num)
private theorem exists_973 (hp : Nat.Prime 973) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 973 ∧ jacobiSym (2 * a : ℕ) 973 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 973 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 973 = 1 :=
  absurd hp (by norm_num)
private theorem exists_974 (hp : Nat.Prime 974) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 974 ∧ jacobiSym (2 * a : ℕ) 974 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 974 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 974 = 1 :=
  absurd hp (by norm_num)
private theorem exists_975 (hp : Nat.Prime 975) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 975 ∧ jacobiSym (2 * a : ℕ) 975 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 975 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 975 = 1 :=
  absurd hp (by norm_num)
private theorem exists_976 (hp : Nat.Prime 976) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 976 ∧ jacobiSym (2 * a : ℕ) 976 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 976 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 976 = 1 :=
  absurd hp (by norm_num)
private theorem exists_977 (hp : Nat.Prime 977) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 977 ∧ jacobiSym (2 * a : ℕ) 977 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 977 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 977 = 1 :=
  ⟨4, by norm_num, by norm_num, jacobi_eq_one_of_sq 424 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 70 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 432 hp (by norm_num) (by norm_num)⟩
private theorem exists_978 (hp : Nat.Prime 978) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 978 ∧ jacobiSym (2 * a : ℕ) 978 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 978 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 978 = 1 :=
  absurd hp (by norm_num)
private theorem exists_979 (hp : Nat.Prime 979) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 979 ∧ jacobiSym (2 * a : ℕ) 979 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 979 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 979 = 1 :=
  absurd hp (by norm_num)
private theorem exists_980 (hp : Nat.Prime 980) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 980 ∧ jacobiSym (2 * a : ℕ) 980 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 980 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 980 = 1 :=
  absurd hp (by norm_num)
private theorem exists_981 (hp : Nat.Prime 981) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 981 ∧ jacobiSym (2 * a : ℕ) 981 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 981 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 981 = 1 :=
  absurd hp (by norm_num)
private theorem exists_982 (hp : Nat.Prime 982) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 982 ∧ jacobiSym (2 * a : ℕ) 982 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 982 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 982 = 1 :=
  absurd hp (by norm_num)
private theorem exists_983 (hp : Nat.Prime 983) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 983 ∧ jacobiSym (2 * a : ℕ) 983 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 983 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 983 = 1 :=
  ⟨7, by norm_num, by norm_num, jacobi_eq_one_of_sq 304 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 416 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 284 hp (by norm_num) (by norm_num)⟩
private theorem exists_984 (hp : Nat.Prime 984) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 984 ∧ jacobiSym (2 * a : ℕ) 984 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 984 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 984 = 1 :=
  absurd hp (by norm_num)
private theorem exists_985 (hp : Nat.Prime 985) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 985 ∧ jacobiSym (2 * a : ℕ) 985 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 985 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 985 = 1 :=
  absurd hp (by norm_num)
private theorem exists_986 (hp : Nat.Prime 986) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 986 ∧ jacobiSym (2 * a : ℕ) 986 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 986 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 986 = 1 :=
  absurd hp (by norm_num)
private theorem exists_987 (hp : Nat.Prime 987) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 987 ∧ jacobiSym (2 * a : ℕ) 987 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 987 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 987 = 1 :=
  absurd hp (by norm_num)
private theorem exists_988 (hp : Nat.Prime 988) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 988 ∧ jacobiSym (2 * a : ℕ) 988 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 988 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 988 = 1 :=
  absurd hp (by norm_num)
private theorem exists_989 (hp : Nat.Prime 989) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 989 ∧ jacobiSym (2 * a : ℕ) 989 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 989 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 989 = 1 :=
  absurd hp (by norm_num)
private theorem exists_990 (hp : Nat.Prime 990) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 990 ∧ jacobiSym (2 * a : ℕ) 990 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 990 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 990 = 1 :=
  absurd hp (by norm_num)
private theorem exists_991 (hp : Nat.Prime 991) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 991 ∧ jacobiSym (2 * a : ℕ) 991 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 991 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 991 = 1 :=
  ⟨29, by norm_num, by norm_num, jacobi_eq_one_of_sq 181 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 428 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 133 hp (by norm_num) (by norm_num)⟩
private theorem exists_992 (hp : Nat.Prime 992) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 992 ∧ jacobiSym (2 * a : ℕ) 992 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 992 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 992 = 1 :=
  absurd hp (by norm_num)
private theorem exists_993 (hp : Nat.Prime 993) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 993 ∧ jacobiSym (2 * a : ℕ) 993 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 993 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 993 = 1 :=
  absurd hp (by norm_num)
private theorem exists_994 (hp : Nat.Prime 994) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 994 ∧ jacobiSym (2 * a : ℕ) 994 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 994 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 994 = 1 :=
  absurd hp (by norm_num)
private theorem exists_995 (hp : Nat.Prime 995) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 995 ∧ jacobiSym (2 * a : ℕ) 995 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 995 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 995 = 1 :=
  absurd hp (by norm_num)
private theorem exists_996 (hp : Nat.Prime 996) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 996 ∧ jacobiSym (2 * a : ℕ) 996 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 996 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 996 = 1 :=
  absurd hp (by norm_num)
private theorem exists_997 (hp : Nat.Prime 997) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 997 ∧ jacobiSym (2 * a : ℕ) 997 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 997 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 997 = 1 :=
  ⟨11, by norm_num, by norm_num, jacobi_eq_one_of_sq 426 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 200 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 46 hp (by norm_num) (by norm_num)⟩
private theorem exists_998 (hp : Nat.Prime 998) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 998 ∧ jacobiSym (2 * a : ℕ) 998 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 998 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 998 = 1 :=
  absurd hp (by norm_num)
private theorem exists_999 (hp : Nat.Prime 999) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 999 ∧ jacobiSym (2 * a : ℕ) 999 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 999 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 999 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1000 (hp : Nat.Prime 1000) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1000 ∧ jacobiSym (2 * a : ℕ) 1000 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1000 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1000 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1001 (hp : Nat.Prime 1001) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1001 ∧ jacobiSym (2 * a : ℕ) 1001 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1001 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1001 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1002 (hp : Nat.Prime 1002) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1002 ∧ jacobiSym (2 * a : ℕ) 1002 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1002 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1002 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1003 (hp : Nat.Prime 1003) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1003 ∧ jacobiSym (2 * a : ℕ) 1003 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1003 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1003 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1004 (hp : Nat.Prime 1004) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1004 ∧ jacobiSym (2 * a : ℕ) 1004 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1004 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1004 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime 1005) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1005 ∧ jacobiSym (2 * a : ℕ) 1005 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1005 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1005 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime 1006) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1006 ∧ jacobiSym (2 * a : ℕ) 1006 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1006 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1006 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime 1007) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1007 ∧ jacobiSym (2 * a : ℕ) 1007 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1007 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1007 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime 1008) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1008 ∧ jacobiSym (2 * a : ℕ) 1008 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1008 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1008 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime 1009) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1009 ∧ jacobiSym (2 * a : ℕ) 1009 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1009 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1009 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 149 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 244 hp (by norm_num) (by norm_num)⟩
private theorem exists_1010 (hp : Nat.Prime 1010) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1010 ∧ jacobiSym (2 * a : ℕ) 1010 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1010 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1010 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1011 (hp : Nat.Prime 1011) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1011 ∧ jacobiSym (2 * a : ℕ) 1011 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1011 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1011 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime 1012) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1012 ∧ jacobiSym (2 * a : ℕ) 1012 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1012 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1012 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime 1013) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1013 ∧ jacobiSym (2 * a : ℕ) 1013 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1013 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1013 = 1 :=
  ⟨12, by norm_num, by norm_num, jacobi_eq_one_of_sq 156 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 34 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 370 hp (by norm_num) (by norm_num)⟩
private theorem exists_1014 (hp : Nat.Prime 1014) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1014 ∧ jacobiSym (2 * a : ℕ) 1014 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1014 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1014 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1015 (hp : Nat.Prime 1015) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1015 ∧ jacobiSym (2 * a : ℕ) 1015 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1015 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1015 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime 1016) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1016 ∧ jacobiSym (2 * a : ℕ) 1016 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1016 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1016 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime 1017) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1017 ∧ jacobiSym (2 * a : ℕ) 1017 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1017 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1017 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime 1018) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1018 ∧ jacobiSym (2 * a : ℕ) 1018 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1018 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1018 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime 1019) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1019 ∧ jacobiSym (2 * a : ℕ) 1019 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1019 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1019 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 375 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 32 hp (by norm_num) (by norm_num)⟩
private theorem exists_1020 (hp : Nat.Prime 1020) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1020 ∧ jacobiSym (2 * a : ℕ) 1020 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1020 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1020 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1021 (hp : Nat.Prime 1021) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1021 ∧ jacobiSym (2 * a : ℕ) 1021 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1021 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1021 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 32 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 106 hp (by norm_num) (by norm_num)⟩
private theorem exists_1022 (hp : Nat.Prime 1022) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1022 ∧ jacobiSym (2 * a : ℕ) 1022 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1022 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1022 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1023 (hp : Nat.Prime 1023) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1023 ∧ jacobiSym (2 * a : ℕ) 1023 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1023 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1023 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime 1024) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1024 ∧ jacobiSym (2 * a : ℕ) 1024 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1024 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1024 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime 1025) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1025 ∧ jacobiSym (2 * a : ℕ) 1025 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1025 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1025 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime 1026) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1026 ∧ jacobiSym (2 * a : ℕ) 1026 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1026 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1026 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime 1027) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1027 ∧ jacobiSym (2 * a : ℕ) 1027 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1027 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1027 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime 1028) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1028 ∧ jacobiSym (2 * a : ℕ) 1028 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1028 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1028 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime 1029) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1029 ∧ jacobiSym (2 * a : ℕ) 1029 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1029 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1029 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime 1030) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1030 ∧ jacobiSym (2 * a : ℕ) 1030 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1030 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1030 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime 1031) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1031 ∧ jacobiSym (2 * a : ℕ) 1031 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1031 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1031 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 154 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 213 hp (by norm_num) (by norm_num)⟩
private theorem exists_1032 (hp : Nat.Prime 1032) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1032 ∧ jacobiSym (2 * a : ℕ) 1032 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1032 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1032 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1033 (hp : Nat.Prime 1033) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1033 ∧ jacobiSym (2 * a : ℕ) 1033 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1033 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1033 = 1 :=
  ⟨7, by norm_num, by norm_num, jacobi_eq_one_of_sq 500 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 499 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 46 hp (by norm_num) (by norm_num)⟩
private theorem exists_1034 (hp : Nat.Prime 1034) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1034 ∧ jacobiSym (2 * a : ℕ) 1034 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1034 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1034 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1035 (hp : Nat.Prime 1035) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1035 ∧ jacobiSym (2 * a : ℕ) 1035 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1035 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1035 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime 1036) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1036 ∧ jacobiSym (2 * a : ℕ) 1036 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1036 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1036 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime 1037) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1037 ∧ jacobiSym (2 * a : ℕ) 1037 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1037 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1037 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime 1038) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1038 ∧ jacobiSym (2 * a : ℕ) 1038 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1038 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1038 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime 1039) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1039 ∧ jacobiSym (2 * a : ℕ) 1039 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1039 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1039 = 1 :=
  ⟨8, by norm_num, by norm_num, jacobi_eq_one_of_sq 4 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 237 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 260 hp (by norm_num) (by norm_num)⟩
private theorem exists_1040 (hp : Nat.Prime 1040) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1040 ∧ jacobiSym (2 * a : ℕ) 1040 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1040 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1040 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1041 (hp : Nat.Prime 1041) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1041 ∧ jacobiSym (2 * a : ℕ) 1041 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1041 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1041 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime 1042) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1042 ∧ jacobiSym (2 * a : ℕ) 1042 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1042 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1042 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime 1043) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1043 ∧ jacobiSym (2 * a : ℕ) 1043 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1043 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1043 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime 1044) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1044 ∧ jacobiSym (2 * a : ℕ) 1044 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1044 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1044 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime 1045) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1045 ∧ jacobiSym (2 * a : ℕ) 1045 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1045 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1045 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime 1046) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1046 ∧ jacobiSym (2 * a : ℕ) 1046 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1046 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1046 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime 1047) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1047 ∧ jacobiSym (2 * a : ℕ) 1047 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1047 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1047 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime 1048) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1048 ∧ jacobiSym (2 * a : ℕ) 1048 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1048 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1048 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime 1049) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1049 ∧ jacobiSym (2 * a : ℕ) 1049 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1049 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1049 = 1 :=
  ⟨16, by norm_num, by norm_num, jacobi_eq_one_of_sq 411 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 208 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 93 hp (by norm_num) (by norm_num)⟩
private theorem exists_1050 (hp : Nat.Prime 1050) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1050 ∧ jacobiSym (2 * a : ℕ) 1050 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1050 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1050 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1051 (hp : Nat.Prime 1051) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1051 ∧ jacobiSym (2 * a : ℕ) 1051 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1051 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1051 = 1 :=
  ⟨15, by norm_num, by norm_num, jacobi_eq_one_of_sq 227 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 184 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 313 hp (by norm_num) (by norm_num)⟩
private theorem exists_1052 (hp : Nat.Prime 1052) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1052 ∧ jacobiSym (2 * a : ℕ) 1052 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1052 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1052 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1053 (hp : Nat.Prime 1053) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1053 ∧ jacobiSym (2 * a : ℕ) 1053 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1053 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1053 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime 1054) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1054 ∧ jacobiSym (2 * a : ℕ) 1054 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1054 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1054 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1055 (hp : Nat.Prime 1055) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1055 ∧ jacobiSym (2 * a : ℕ) 1055 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1055 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1055 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1056 (hp : Nat.Prime 1056) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1056 ∧ jacobiSym (2 * a : ℕ) 1056 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1056 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1056 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1057 (hp : Nat.Prime 1057) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1057 ∧ jacobiSym (2 * a : ℕ) 1057 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1057 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1057 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1058 (hp : Nat.Prime 1058) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1058 ∧ jacobiSym (2 * a : ℕ) 1058 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1058 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1058 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1059 (hp : Nat.Prime 1059) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1059 ∧ jacobiSym (2 * a : ℕ) 1059 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1059 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1059 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1060 (hp : Nat.Prime 1060) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1060 ∧ jacobiSym (2 * a : ℕ) 1060 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1060 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1060 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1061 (hp : Nat.Prime 1061) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1061 ∧ jacobiSym (2 * a : ℕ) 1061 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1061 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1061 = 1 :=
  ⟨13, by norm_num, by norm_num, jacobi_eq_one_of_sq 190 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 387 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 311 hp (by norm_num) (by norm_num)⟩
private theorem exists_1062 (hp : Nat.Prime 1062) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1062 ∧ jacobiSym (2 * a : ℕ) 1062 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1062 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1062 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1063 (hp : Nat.Prime 1063) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1063 ∧ jacobiSym (2 * a : ℕ) 1063 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1063 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1063 = 1 :=
  ⟨4, by norm_num, by norm_num, jacobi_eq_one_of_sq 244 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 503 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 398 hp (by norm_num) (by norm_num)⟩
private theorem exists_1064 (hp : Nat.Prime 1064) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1064 ∧ jacobiSym (2 * a : ℕ) 1064 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1064 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1064 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1065 (hp : Nat.Prime 1065) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1065 ∧ jacobiSym (2 * a : ℕ) 1065 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1065 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1065 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1066 (hp : Nat.Prime 1066) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1066 ∧ jacobiSym (2 * a : ℕ) 1066 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1066 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1066 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1067 (hp : Nat.Prime 1067) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1067 ∧ jacobiSym (2 * a : ℕ) 1067 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1067 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1067 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1068 (hp : Nat.Prime 1068) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1068 ∧ jacobiSym (2 * a : ℕ) 1068 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1068 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1068 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1069 (hp : Nat.Prime 1069) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1069 ∧ jacobiSym (2 * a : ℕ) 1069 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1069 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1069 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 317 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 518 hp (by norm_num) (by norm_num)⟩
private theorem exists_1070 (hp : Nat.Prime 1070) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1070 ∧ jacobiSym (2 * a : ℕ) 1070 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1070 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1070 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1071 (hp : Nat.Prime 1071) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1071 ∧ jacobiSym (2 * a : ℕ) 1071 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1071 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1071 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1072 (hp : Nat.Prime 1072) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1072 ∧ jacobiSym (2 * a : ℕ) 1072 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1072 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1072 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1073 (hp : Nat.Prime 1073) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1073 ∧ jacobiSym (2 * a : ℕ) 1073 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1073 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1073 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1074 (hp : Nat.Prime 1074) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1074 ∧ jacobiSym (2 * a : ℕ) 1074 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1074 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1074 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1075 (hp : Nat.Prime 1075) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1075 ∧ jacobiSym (2 * a : ℕ) 1075 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1075 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1075 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1076 (hp : Nat.Prime 1076) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1076 ∧ jacobiSym (2 * a : ℕ) 1076 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1076 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1076 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1077 (hp : Nat.Prime 1077) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1077 ∧ jacobiSym (2 * a : ℕ) 1077 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1077 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1077 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1078 (hp : Nat.Prime 1078) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1078 ∧ jacobiSym (2 * a : ℕ) 1078 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1078 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1078 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1079 (hp : Nat.Prime 1079) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1079 ∧ jacobiSym (2 * a : ℕ) 1079 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1079 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1079 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1080 (hp : Nat.Prime 1080) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1080 ∧ jacobiSym (2 * a : ℕ) 1080 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1080 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1080 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1081 (hp : Nat.Prime 1081) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1081 ∧ jacobiSym (2 * a : ℕ) 1081 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1081 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1081 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1082 (hp : Nat.Prime 1082) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1082 ∧ jacobiSym (2 * a : ℕ) 1082 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1082 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1082 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1083 (hp : Nat.Prime 1083) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1083 ∧ jacobiSym (2 * a : ℕ) 1083 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1083 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1083 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1084 (hp : Nat.Prime 1084) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1084 ∧ jacobiSym (2 * a : ℕ) 1084 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1084 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1084 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1085 (hp : Nat.Prime 1085) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1085 ∧ jacobiSym (2 * a : ℕ) 1085 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1085 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1085 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1086 (hp : Nat.Prime 1086) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1086 ∧ jacobiSym (2 * a : ℕ) 1086 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1086 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1086 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1087 (hp : Nat.Prime 1087) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1087 ∧ jacobiSym (2 * a : ℕ) 1087 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1087 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1087 = 1 :=
  ⟨4, by norm_num, by norm_num, jacobi_eq_one_of_sq 66 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 333 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 136 hp (by norm_num) (by norm_num)⟩
private theorem exists_1088 (hp : Nat.Prime 1088) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1088 ∧ jacobiSym (2 * a : ℕ) 1088 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1088 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1088 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1089 (hp : Nat.Prime 1089) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1089 ∧ jacobiSym (2 * a : ℕ) 1089 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1089 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1089 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1090 (hp : Nat.Prime 1090) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1090 ∧ jacobiSym (2 * a : ℕ) 1090 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1090 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1090 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1091 (hp : Nat.Prime 1091) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1091 ∧ jacobiSym (2 * a : ℕ) 1091 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1091 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1091 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 348 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 423 hp (by norm_num) (by norm_num)⟩
private theorem exists_1092 (hp : Nat.Prime 1092) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1092 ∧ jacobiSym (2 * a : ℕ) 1092 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1092 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1092 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1093 (hp : Nat.Prime 1093) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1093 ∧ jacobiSym (2 * a : ℕ) 1093 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1093 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1093 = 1 :=
  ⟨18, by norm_num, by norm_num, jacobi_eq_one_of_sq 6 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 125 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 476 hp (by norm_num) (by norm_num)⟩
private theorem exists_1094 (hp : Nat.Prime 1094) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1094 ∧ jacobiSym (2 * a : ℕ) 1094 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1094 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1094 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1095 (hp : Nat.Prime 1095) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1095 ∧ jacobiSym (2 * a : ℕ) 1095 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1095 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1095 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1096 (hp : Nat.Prime 1096) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1096 ∧ jacobiSym (2 * a : ℕ) 1096 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1096 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1096 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1097 (hp : Nat.Prime 1097) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1097 ∧ jacobiSym (2 * a : ℕ) 1097 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1097 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1097 = 1 :=
  ⟨4, by norm_num, by norm_num, jacobi_eq_one_of_sq 283 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 47 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 265 hp (by norm_num) (by norm_num)⟩
private theorem exists_1098 (hp : Nat.Prime 1098) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1098 ∧ jacobiSym (2 * a : ℕ) 1098 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1098 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1098 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1099 (hp : Nat.Prime 1099) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1099 ∧ jacobiSym (2 * a : ℕ) 1099 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1099 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1099 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1100 (hp : Nat.Prime 1100) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1100 ∧ jacobiSym (2 * a : ℕ) 1100 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1100 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1100 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1101 (hp : Nat.Prime 1101) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1101 ∧ jacobiSym (2 * a : ℕ) 1101 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1101 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1101 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime 1102) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1102 ∧ jacobiSym (2 * a : ℕ) 1102 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1102 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1102 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime 1103) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1103 ∧ jacobiSym (2 * a : ℕ) 1103 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1103 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1103 = 1 :=
  ⟨6, by norm_num, by norm_num, jacobi_eq_one_of_sq 94 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 253 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 465 hp (by norm_num) (by norm_num)⟩
private theorem exists_1104 (hp : Nat.Prime 1104) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1104 ∧ jacobiSym (2 * a : ℕ) 1104 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1104 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1104 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1105 (hp : Nat.Prime 1105) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1105 ∧ jacobiSym (2 * a : ℕ) 1105 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1105 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1105 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime 1106) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1106 ∧ jacobiSym (2 * a : ℕ) 1106 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1106 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1106 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime 1107) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1107 ∧ jacobiSym (2 * a : ℕ) 1107 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1107 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1107 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime 1108) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1108 ∧ jacobiSym (2 * a : ℕ) 1108 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1108 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1108 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime 1109) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1109 ∧ jacobiSym (2 * a : ℕ) 1109 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1109 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1109 = 1 :=
  ⟨12, by norm_num, by norm_num, jacobi_eq_one_of_sq 258 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 534 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 365 hp (by norm_num) (by norm_num)⟩
private theorem exists_1110 (hp : Nat.Prime 1110) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1110 ∧ jacobiSym (2 * a : ℕ) 1110 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1110 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1110 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1111 (hp : Nat.Prime 1111) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1111 ∧ jacobiSym (2 * a : ℕ) 1111 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1111 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1111 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime 1112) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1112 ∧ jacobiSym (2 * a : ℕ) 1112 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1112 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1112 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime 1113) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1113 ∧ jacobiSym (2 * a : ℕ) 1113 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1113 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1113 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime 1114) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1114 ∧ jacobiSym (2 * a : ℕ) 1114 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1114 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1114 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime 1115) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1115 ∧ jacobiSym (2 * a : ℕ) 1115 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1115 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1115 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime 1116) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1116 ∧ jacobiSym (2 * a : ℕ) 1116 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1116 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1116 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime 1117) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1117 ∧ jacobiSym (2 * a : ℕ) 1117 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1117 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1117 = 1 :=
  ⟨18, by norm_num, by norm_num, jacobi_eq_one_of_sq 6 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 450 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 290 hp (by norm_num) (by norm_num)⟩
private theorem exists_1118 (hp : Nat.Prime 1118) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1118 ∧ jacobiSym (2 * a : ℕ) 1118 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1118 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1118 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1119 (hp : Nat.Prime 1119) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1119 ∧ jacobiSym (2 * a : ℕ) 1119 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1119 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1119 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime 1120) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1120 ∧ jacobiSym (2 * a : ℕ) 1120 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1120 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1120 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime 1121) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1121 ∧ jacobiSym (2 * a : ℕ) 1121 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1121 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1121 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime 1122) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1122 ∧ jacobiSym (2 * a : ℕ) 1122 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1122 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1122 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime 1123) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1123 ∧ jacobiSym (2 * a : ℕ) 1123 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1123 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1123 = 1 :=
  ⟨5, by norm_num, by norm_num, jacobi_eq_one_of_sq 75 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 212 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 309 hp (by norm_num) (by norm_num)⟩
private theorem exists_1124 (hp : Nat.Prime 1124) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1124 ∧ jacobiSym (2 * a : ℕ) 1124 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1124 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1124 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1125 (hp : Nat.Prime 1125) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1125 ∧ jacobiSym (2 * a : ℕ) 1125 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1125 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1125 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime 1126) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1126 ∧ jacobiSym (2 * a : ℕ) 1126 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1126 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1126 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime 1127) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1127 ∧ jacobiSym (2 * a : ℕ) 1127 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1127 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1127 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime 1128) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1128 ∧ jacobiSym (2 * a : ℕ) 1128 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1128 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1128 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime 1129) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1129 ∧ jacobiSym (2 * a : ℕ) 1129 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1129 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1129 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 365 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 474 hp (by norm_num) (by norm_num)⟩
private theorem exists_1130 (hp : Nat.Prime 1130) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1130 ∧ jacobiSym (2 * a : ℕ) 1130 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1130 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1130 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1131 (hp : Nat.Prime 1131) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1131 ∧ jacobiSym (2 * a : ℕ) 1131 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1131 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1131 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime 1132) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1132 ∧ jacobiSym (2 * a : ℕ) 1132 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1132 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1132 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime 1133) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1133 ∧ jacobiSym (2 * a : ℕ) 1133 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1133 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1133 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime 1134) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1134 ∧ jacobiSym (2 * a : ℕ) 1134 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1134 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1134 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime 1135) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1135 ∧ jacobiSym (2 * a : ℕ) 1135 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1135 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1135 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime 1136) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1136 ∧ jacobiSym (2 * a : ℕ) 1136 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1136 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1136 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime 1137) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1137 ∧ jacobiSym (2 * a : ℕ) 1137 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1137 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1137 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime 1138) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1138 ∧ jacobiSym (2 * a : ℕ) 1138 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1138 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1138 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime 1139) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1139 ∧ jacobiSym (2 * a : ℕ) 1139 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1139 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1139 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime 1140) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1140 ∧ jacobiSym (2 * a : ℕ) 1140 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1140 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1140 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime 1141) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1141 ∧ jacobiSym (2 * a : ℕ) 1141 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1141 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1141 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime 1142) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1142 ∧ jacobiSym (2 * a : ℕ) 1142 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1142 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1142 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime 1143) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1143 ∧ jacobiSym (2 * a : ℕ) 1143 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1143 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1143 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime 1144) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1144 ∧ jacobiSym (2 * a : ℕ) 1144 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1144 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1144 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime 1145) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1145 ∧ jacobiSym (2 * a : ℕ) 1145 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1145 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1145 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime 1146) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1146 ∧ jacobiSym (2 * a : ℕ) 1146 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1146 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1146 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime 1147) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1147 ∧ jacobiSym (2 * a : ℕ) 1147 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1147 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1147 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime 1148) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1148 ∧ jacobiSym (2 * a : ℕ) 1148 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1148 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1148 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime 1149) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1149 ∧ jacobiSym (2 * a : ℕ) 1149 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1149 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1149 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime 1150) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1150 ∧ jacobiSym (2 * a : ℕ) 1150 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1150 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1150 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1151 (hp : Nat.Prime 1151) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1151 ∧ jacobiSym (2 * a : ℕ) 1151 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1151 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1151 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 173 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 34 hp (by norm_num) (by norm_num)⟩
private theorem exists_1152 (hp : Nat.Prime 1152) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1152 ∧ jacobiSym (2 * a : ℕ) 1152 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1152 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1152 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1153 (hp : Nat.Prime 1153) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1153 ∧ jacobiSym (2 * a : ℕ) 1153 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1153 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1153 = 1 :=
  ⟨18, by norm_num, by norm_num, jacobi_eq_one_of_sq 6 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 231 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 119 hp (by norm_num) (by norm_num)⟩
private theorem exists_1154 (hp : Nat.Prime 1154) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1154 ∧ jacobiSym (2 * a : ℕ) 1154 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1154 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1154 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1155 (hp : Nat.Prime 1155) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1155 ∧ jacobiSym (2 * a : ℕ) 1155 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1155 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1155 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1156 (hp : Nat.Prime 1156) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1156 ∧ jacobiSym (2 * a : ℕ) 1156 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1156 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1156 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1157 (hp : Nat.Prime 1157) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1157 ∧ jacobiSym (2 * a : ℕ) 1157 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1157 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1157 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1158 (hp : Nat.Prime 1158) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1158 ∧ jacobiSym (2 * a : ℕ) 1158 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1158 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1158 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1159 (hp : Nat.Prime 1159) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1159 ∧ jacobiSym (2 * a : ℕ) 1159 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1159 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1159 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1160 (hp : Nat.Prime 1160) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1160 ∧ jacobiSym (2 * a : ℕ) 1160 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1160 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1160 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1161 (hp : Nat.Prime 1161) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1161 ∧ jacobiSym (2 * a : ℕ) 1161 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1161 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1161 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1162 (hp : Nat.Prime 1162) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1162 ∧ jacobiSym (2 * a : ℕ) 1162 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1162 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1162 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1163 (hp : Nat.Prime 1163) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1163 ∧ jacobiSym (2 * a : ℕ) 1163 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1163 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1163 = 1 :=
  ⟨6, by norm_num, by norm_num, jacobi_eq_one_of_sq 213 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 536 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 196 hp (by norm_num) (by norm_num)⟩
private theorem exists_1164 (hp : Nat.Prime 1164) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1164 ∧ jacobiSym (2 * a : ℕ) 1164 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1164 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1164 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1165 (hp : Nat.Prime 1165) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1165 ∧ jacobiSym (2 * a : ℕ) 1165 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1165 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1165 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1166 (hp : Nat.Prime 1166) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1166 ∧ jacobiSym (2 * a : ℕ) 1166 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1166 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1166 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1167 (hp : Nat.Prime 1167) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1167 ∧ jacobiSym (2 * a : ℕ) 1167 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1167 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1167 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1168 (hp : Nat.Prime 1168) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1168 ∧ jacobiSym (2 * a : ℕ) 1168 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1168 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1168 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1169 (hp : Nat.Prime 1169) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1169 ∧ jacobiSym (2 * a : ℕ) 1169 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1169 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1169 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1170 (hp : Nat.Prime 1170) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1170 ∧ jacobiSym (2 * a : ℕ) 1170 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1170 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1170 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1171 (hp : Nat.Prime 1171) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1171 ∧ jacobiSym (2 * a : ℕ) 1171 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1171 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1171 = 1 :=
  ⟨18, by norm_num, by norm_num, jacobi_eq_one_of_sq 6 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 580 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 369 hp (by norm_num) (by norm_num)⟩
private theorem exists_1172 (hp : Nat.Prime 1172) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1172 ∧ jacobiSym (2 * a : ℕ) 1172 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1172 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1172 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1173 (hp : Nat.Prime 1173) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1173 ∧ jacobiSym (2 * a : ℕ) 1173 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1173 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1173 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1174 (hp : Nat.Prime 1174) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1174 ∧ jacobiSym (2 * a : ℕ) 1174 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1174 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1174 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1175 (hp : Nat.Prime 1175) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1175 ∧ jacobiSym (2 * a : ℕ) 1175 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1175 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1175 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1176 (hp : Nat.Prime 1176) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1176 ∧ jacobiSym (2 * a : ℕ) 1176 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1176 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1176 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1177 (hp : Nat.Prime 1177) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1177 ∧ jacobiSym (2 * a : ℕ) 1177 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1177 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1177 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1178 (hp : Nat.Prime 1178) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1178 ∧ jacobiSym (2 * a : ℕ) 1178 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1178 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1178 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1179 (hp : Nat.Prime 1179) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1179 ∧ jacobiSym (2 * a : ℕ) 1179 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1179 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1179 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1180 (hp : Nat.Prime 1180) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1180 ∧ jacobiSym (2 * a : ℕ) 1180 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1180 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1180 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1181 (hp : Nat.Prime 1181) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1181 ∧ jacobiSym (2 * a : ℕ) 1181 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1181 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1181 = 1 :=
  ⟨10, by norm_num, by norm_num, jacobi_eq_one_of_sq 228 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 538 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 504 hp (by norm_num) (by norm_num)⟩
private theorem exists_1182 (hp : Nat.Prime 1182) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1182 ∧ jacobiSym (2 * a : ℕ) 1182 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1182 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1182 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1183 (hp : Nat.Prime 1183) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1183 ∧ jacobiSym (2 * a : ℕ) 1183 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1183 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1183 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1184 (hp : Nat.Prime 1184) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1184 ∧ jacobiSym (2 * a : ℕ) 1184 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1184 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1184 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1185 (hp : Nat.Prime 1185) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1185 ∧ jacobiSym (2 * a : ℕ) 1185 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1185 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1185 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1186 (hp : Nat.Prime 1186) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1186 ∧ jacobiSym (2 * a : ℕ) 1186 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1186 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1186 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1187 (hp : Nat.Prime 1187) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1187 ∧ jacobiSym (2 * a : ℕ) 1187 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1187 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1187 = 1 :=
  ⟨6, by norm_num, by norm_num, jacobi_eq_one_of_sq 363 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 226 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 158 hp (by norm_num) (by norm_num)⟩
private theorem exists_1188 (hp : Nat.Prime 1188) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1188 ∧ jacobiSym (2 * a : ℕ) 1188 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1188 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1188 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1189 (hp : Nat.Prime 1189) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1189 ∧ jacobiSym (2 * a : ℕ) 1189 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1189 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1189 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1190 (hp : Nat.Prime 1190) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1190 ∧ jacobiSym (2 * a : ℕ) 1190 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1190 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1190 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1191 (hp : Nat.Prime 1191) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1191 ∧ jacobiSym (2 * a : ℕ) 1191 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1191 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1191 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1192 (hp : Nat.Prime 1192) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1192 ∧ jacobiSym (2 * a : ℕ) 1192 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1192 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1192 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1193 (hp : Nat.Prime 1193) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1193 ∧ jacobiSym (2 * a : ℕ) 1193 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1193 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1193 = 1 :=
  ⟨11, by norm_num, by norm_num, jacobi_eq_one_of_sq 441 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 261 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 576 hp (by norm_num) (by norm_num)⟩
private theorem exists_1194 (hp : Nat.Prime 1194) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1194 ∧ jacobiSym (2 * a : ℕ) 1194 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1194 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1194 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1195 (hp : Nat.Prime 1195) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1195 ∧ jacobiSym (2 * a : ℕ) 1195 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1195 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1195 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1196 (hp : Nat.Prime 1196) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1196 ∧ jacobiSym (2 * a : ℕ) 1196 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1196 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1196 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1197 (hp : Nat.Prime 1197) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1197 ∧ jacobiSym (2 * a : ℕ) 1197 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1197 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1197 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1198 (hp : Nat.Prime 1198) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1198 ∧ jacobiSym (2 * a : ℕ) 1198 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1198 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1198 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1199 (hp : Nat.Prime 1199) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1199 ∧ jacobiSym (2 * a : ℕ) 1199 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1199 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1199 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1200 (hp : Nat.Prime 1200) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1200 ∧ jacobiSym (2 * a : ℕ) 1200 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1200 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1200 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1201 (hp : Nat.Prime 1201) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1201 ∧ jacobiSym (2 * a : ℕ) 1201 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1201 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1201 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 538 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 155 hp (by norm_num) (by norm_num)⟩
private theorem exists_1202 (hp : Nat.Prime 1202) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1202 ∧ jacobiSym (2 * a : ℕ) 1202 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1202 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1202 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1203 (hp : Nat.Prime 1203) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1203 ∧ jacobiSym (2 * a : ℕ) 1203 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1203 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1203 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1204 (hp : Nat.Prime 1204) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1204 ∧ jacobiSym (2 * a : ℕ) 1204 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1204 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1204 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1205 (hp : Nat.Prime 1205) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1205 ∧ jacobiSym (2 * a : ℕ) 1205 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1205 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1205 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1206 (hp : Nat.Prime 1206) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1206 ∧ jacobiSym (2 * a : ℕ) 1206 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1206 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1206 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1207 (hp : Nat.Prime 1207) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1207 ∧ jacobiSym (2 * a : ℕ) 1207 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1207 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1207 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1208 (hp : Nat.Prime 1208) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1208 ∧ jacobiSym (2 * a : ℕ) 1208 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1208 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1208 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1209 (hp : Nat.Prime 1209) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1209 ∧ jacobiSym (2 * a : ℕ) 1209 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1209 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1209 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1210 (hp : Nat.Prime 1210) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1210 ∧ jacobiSym (2 * a : ℕ) 1210 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1210 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1210 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1211 (hp : Nat.Prime 1211) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1211 ∧ jacobiSym (2 * a : ℕ) 1211 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1211 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1211 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1212 (hp : Nat.Prime 1212) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1212 ∧ jacobiSym (2 * a : ℕ) 1212 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1212 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1212 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1213 (hp : Nat.Prime 1213) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1213 ∧ jacobiSym (2 * a : ℕ) 1213 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1213 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1213 = 1 :=
  ⟨20, by norm_num, by norm_num, jacobi_eq_one_of_sq 362 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 580 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 441 hp (by norm_num) (by norm_num)⟩
private theorem exists_1214 (hp : Nat.Prime 1214) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1214 ∧ jacobiSym (2 * a : ℕ) 1214 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1214 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1214 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1215 (hp : Nat.Prime 1215) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1215 ∧ jacobiSym (2 * a : ℕ) 1215 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1215 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1215 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1216 (hp : Nat.Prime 1216) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1216 ∧ jacobiSym (2 * a : ℕ) 1216 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1216 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1216 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1217 (hp : Nat.Prime 1217) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1217 ∧ jacobiSym (2 * a : ℕ) 1217 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1217 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1217 = 1 :=
  ⟨21, by norm_num, by norm_num, jacobi_eq_one_of_sq 178 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 458 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 88 hp (by norm_num) (by norm_num)⟩
private theorem exists_1218 (hp : Nat.Prime 1218) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1218 ∧ jacobiSym (2 * a : ℕ) 1218 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1218 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1218 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1219 (hp : Nat.Prime 1219) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1219 ∧ jacobiSym (2 * a : ℕ) 1219 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1219 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1219 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1220 (hp : Nat.Prime 1220) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1220 ∧ jacobiSym (2 * a : ℕ) 1220 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1220 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1220 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1221 (hp : Nat.Prime 1221) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1221 ∧ jacobiSym (2 * a : ℕ) 1221 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1221 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1221 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1222 (hp : Nat.Prime 1222) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1222 ∧ jacobiSym (2 * a : ℕ) 1222 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1222 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1222 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1223 (hp : Nat.Prime 1223) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1223 ∧ jacobiSym (2 * a : ℕ) 1223 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1223 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1223 = 1 :=
  ⟨7, by norm_num, by norm_num, jacobi_eq_one_of_sq 434 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 464 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 175 hp (by norm_num) (by norm_num)⟩
private theorem exists_1224 (hp : Nat.Prime 1224) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1224 ∧ jacobiSym (2 * a : ℕ) 1224 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1224 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1224 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1225 (hp : Nat.Prime 1225) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1225 ∧ jacobiSym (2 * a : ℕ) 1225 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1225 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1225 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1226 (hp : Nat.Prime 1226) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1226 ∧ jacobiSym (2 * a : ℕ) 1226 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1226 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1226 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1227 (hp : Nat.Prime 1227) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1227 ∧ jacobiSym (2 * a : ℕ) 1227 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1227 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1227 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1228 (hp : Nat.Prime 1228) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1228 ∧ jacobiSym (2 * a : ℕ) 1228 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1228 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1228 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1229 (hp : Nat.Prime 1229) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1229 ∧ jacobiSym (2 * a : ℕ) 1229 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1229 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1229 = 1 :=
  ⟨13, by norm_num, by norm_num, jacobi_eq_one_of_sq 287 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 100 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 117 hp (by norm_num) (by norm_num)⟩
private theorem exists_1230 (hp : Nat.Prime 1230) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1230 ∧ jacobiSym (2 * a : ℕ) 1230 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1230 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1230 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1231 (hp : Nat.Prime 1231) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1231 ∧ jacobiSym (2 * a : ℕ) 1231 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1231 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1231 = 1 :=
  ⟨8, by norm_num, by norm_num, jacobi_eq_one_of_sq 4 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 524 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 36 hp (by norm_num) (by norm_num)⟩
private theorem exists_1232 (hp : Nat.Prime 1232) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1232 ∧ jacobiSym (2 * a : ℕ) 1232 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1232 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1232 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1233 (hp : Nat.Prime 1233) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1233 ∧ jacobiSym (2 * a : ℕ) 1233 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1233 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1233 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1234 (hp : Nat.Prime 1234) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1234 ∧ jacobiSym (2 * a : ℕ) 1234 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1234 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1234 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1235 (hp : Nat.Prime 1235) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1235 ∧ jacobiSym (2 * a : ℕ) 1235 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1235 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1235 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1236 (hp : Nat.Prime 1236) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1236 ∧ jacobiSym (2 * a : ℕ) 1236 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1236 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1236 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1237 (hp : Nat.Prime 1237) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1237 ∧ jacobiSym (2 * a : ℕ) 1237 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1237 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1237 = 1 :=
  ⟨6, by norm_num, by norm_num, jacobi_eq_one_of_sq 555 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 277 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 350 hp (by norm_num) (by norm_num)⟩
private theorem exists_1238 (hp : Nat.Prime 1238) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1238 ∧ jacobiSym (2 * a : ℕ) 1238 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1238 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1238 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1239 (hp : Nat.Prime 1239) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1239 ∧ jacobiSym (2 * a : ℕ) 1239 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1239 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1239 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1240 (hp : Nat.Prime 1240) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1240 ∧ jacobiSym (2 * a : ℕ) 1240 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1240 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1240 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1241 (hp : Nat.Prime 1241) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1241 ∧ jacobiSym (2 * a : ℕ) 1241 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1241 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1241 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1242 (hp : Nat.Prime 1242) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1242 ∧ jacobiSym (2 * a : ℕ) 1242 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1242 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1242 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1243 (hp : Nat.Prime 1243) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1243 ∧ jacobiSym (2 * a : ℕ) 1243 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1243 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1243 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1244 (hp : Nat.Prime 1244) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1244 ∧ jacobiSym (2 * a : ℕ) 1244 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1244 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1244 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1245 (hp : Nat.Prime 1245) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1245 ∧ jacobiSym (2 * a : ℕ) 1245 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1245 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1245 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1246 (hp : Nat.Prime 1246) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1246 ∧ jacobiSym (2 * a : ℕ) 1246 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1246 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1246 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1247 (hp : Nat.Prime 1247) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1247 ∧ jacobiSym (2 * a : ℕ) 1247 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1247 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1247 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1248 (hp : Nat.Prime 1248) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1248 ∧ jacobiSym (2 * a : ℕ) 1248 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1248 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1248 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1249 (hp : Nat.Prime 1249) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1249 ∧ jacobiSym (2 * a : ℕ) 1249 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1249 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1249 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 517 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 440 hp (by norm_num) (by norm_num)⟩
private theorem exists_1250 (hp : Nat.Prime 1250) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1250 ∧ jacobiSym (2 * a : ℕ) 1250 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1250 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1250 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1251 (hp : Nat.Prime 1251) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1251 ∧ jacobiSym (2 * a : ℕ) 1251 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1251 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1251 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1252 (hp : Nat.Prime 1252) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1252 ∧ jacobiSym (2 * a : ℕ) 1252 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1252 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1252 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1253 (hp : Nat.Prime 1253) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1253 ∧ jacobiSym (2 * a : ℕ) 1253 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1253 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1253 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1254 (hp : Nat.Prime 1254) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1254 ∧ jacobiSym (2 * a : ℕ) 1254 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1254 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1254 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1255 (hp : Nat.Prime 1255) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1255 ∧ jacobiSym (2 * a : ℕ) 1255 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1255 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1255 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1256 (hp : Nat.Prime 1256) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1256 ∧ jacobiSym (2 * a : ℕ) 1256 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1256 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1256 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1257 (hp : Nat.Prime 1257) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1257 ∧ jacobiSym (2 * a : ℕ) 1257 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1257 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1257 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1258 (hp : Nat.Prime 1258) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1258 ∧ jacobiSym (2 * a : ℕ) 1258 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1258 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1258 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1259 (hp : Nat.Prime 1259) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1259 ∧ jacobiSym (2 * a : ℕ) 1259 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1259 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1259 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 480 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 71 hp (by norm_num) (by norm_num)⟩
private theorem exists_1260 (hp : Nat.Prime 1260) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1260 ∧ jacobiSym (2 * a : ℕ) 1260 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1260 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1260 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1261 (hp : Nat.Prime 1261) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1261 ∧ jacobiSym (2 * a : ℕ) 1261 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1261 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1261 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1262 (hp : Nat.Prime 1262) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1262 ∧ jacobiSym (2 * a : ℕ) 1262 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1262 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1262 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1263 (hp : Nat.Prime 1263) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1263 ∧ jacobiSym (2 * a : ℕ) 1263 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1263 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1263 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1264 (hp : Nat.Prime 1264) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1264 ∧ jacobiSym (2 * a : ℕ) 1264 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1264 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1264 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1265 (hp : Nat.Prime 1265) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1265 ∧ jacobiSym (2 * a : ℕ) 1265 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1265 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1265 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1266 (hp : Nat.Prime 1266) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1266 ∧ jacobiSym (2 * a : ℕ) 1266 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1266 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1266 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1267 (hp : Nat.Prime 1267) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1267 ∧ jacobiSym (2 * a : ℕ) 1267 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1267 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1267 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1268 (hp : Nat.Prime 1268) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1268 ∧ jacobiSym (2 * a : ℕ) 1268 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1268 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1268 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1269 (hp : Nat.Prime 1269) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1269 ∧ jacobiSym (2 * a : ℕ) 1269 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1269 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1269 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1270 (hp : Nat.Prime 1270) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1270 ∧ jacobiSym (2 * a : ℕ) 1270 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1270 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1270 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1271 (hp : Nat.Prime 1271) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1271 ∧ jacobiSym (2 * a : ℕ) 1271 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1271 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1271 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1272 (hp : Nat.Prime 1272) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1272 ∧ jacobiSym (2 * a : ℕ) 1272 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1272 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1272 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1273 (hp : Nat.Prime 1273) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1273 ∧ jacobiSym (2 * a : ℕ) 1273 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1273 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1273 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1274 (hp : Nat.Prime 1274) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1274 ∧ jacobiSym (2 * a : ℕ) 1274 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1274 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1274 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1275 (hp : Nat.Prime 1275) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1275 ∧ jacobiSym (2 * a : ℕ) 1275 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1275 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1275 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1276 (hp : Nat.Prime 1276) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1276 ∧ jacobiSym (2 * a : ℕ) 1276 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1276 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1276 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1277 (hp : Nat.Prime 1277) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1277 ∧ jacobiSym (2 * a : ℕ) 1277 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1277 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1277 = 1 :=
  ⟨18, by norm_num, by norm_num, jacobi_eq_one_of_sq 6 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 40 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 310 hp (by norm_num) (by norm_num)⟩
private theorem exists_1278 (hp : Nat.Prime 1278) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1278 ∧ jacobiSym (2 * a : ℕ) 1278 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1278 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1278 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1279 (hp : Nat.Prime 1279) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1279 ∧ jacobiSym (2 * a : ℕ) 1279 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1279 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1279 = 1 :=
  ⟨9, by norm_num, by norm_num, jacobi_eq_one_of_sq 592 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 320 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 152 hp (by norm_num) (by norm_num)⟩
private theorem exists_1280 (hp : Nat.Prime 1280) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1280 ∧ jacobiSym (2 * a : ℕ) 1280 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1280 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1280 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1281 (hp : Nat.Prime 1281) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1281 ∧ jacobiSym (2 * a : ℕ) 1281 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1281 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1281 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1282 (hp : Nat.Prime 1282) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1282 ∧ jacobiSym (2 * a : ℕ) 1282 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1282 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1282 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1283 (hp : Nat.Prime 1283) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1283 ∧ jacobiSym (2 * a : ℕ) 1283 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1283 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1283 = 1 :=
  ⟨6, by norm_num, by norm_num, jacobi_eq_one_of_sq 582 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 51 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 215 hp (by norm_num) (by norm_num)⟩
private theorem exists_1284 (hp : Nat.Prime 1284) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1284 ∧ jacobiSym (2 * a : ℕ) 1284 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1284 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1284 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1285 (hp : Nat.Prime 1285) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1285 ∧ jacobiSym (2 * a : ℕ) 1285 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1285 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1285 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1286 (hp : Nat.Prime 1286) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1286 ∧ jacobiSym (2 * a : ℕ) 1286 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1286 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1286 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1287 (hp : Nat.Prime 1287) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1287 ∧ jacobiSym (2 * a : ℕ) 1287 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1287 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1287 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1288 (hp : Nat.Prime 1288) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1288 ∧ jacobiSym (2 * a : ℕ) 1288 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1288 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1288 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1289 (hp : Nat.Prime 1289) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1289 ∧ jacobiSym (2 * a : ℕ) 1289 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1289 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1289 = 1 :=
  ⟨9, by norm_num, by norm_num, jacobi_eq_one_of_sq 285 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 37 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 335 hp (by norm_num) (by norm_num)⟩
private theorem exists_1290 (hp : Nat.Prime 1290) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1290 ∧ jacobiSym (2 * a : ℕ) 1290 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1290 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1290 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1291 (hp : Nat.Prime 1291) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1291 ∧ jacobiSym (2 * a : ℕ) 1291 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1291 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1291 = 1 :=
  ⟨8, by norm_num, by norm_num, jacobi_eq_one_of_sq 4 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 463 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 269 hp (by norm_num) (by norm_num)⟩
private theorem exists_1292 (hp : Nat.Prime 1292) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1292 ∧ jacobiSym (2 * a : ℕ) 1292 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1292 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1292 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1293 (hp : Nat.Prime 1293) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1293 ∧ jacobiSym (2 * a : ℕ) 1293 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1293 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1293 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1294 (hp : Nat.Prime 1294) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1294 ∧ jacobiSym (2 * a : ℕ) 1294 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1294 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1294 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1295 (hp : Nat.Prime 1295) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1295 ∧ jacobiSym (2 * a : ℕ) 1295 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1295 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1295 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1296 (hp : Nat.Prime 1296) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1296 ∧ jacobiSym (2 * a : ℕ) 1296 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1296 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1296 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1297 (hp : Nat.Prime 1297) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1297 ∧ jacobiSym (2 * a : ℕ) 1297 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1297 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1297 = 1 :=
  ⟨7, by norm_num, by norm_num, jacobi_eq_one_of_sq 334 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 207 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 247 hp (by norm_num) (by norm_num)⟩
private theorem exists_1298 (hp : Nat.Prime 1298) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1298 ∧ jacobiSym (2 * a : ℕ) 1298 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1298 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1298 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1299 (hp : Nat.Prime 1299) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1299 ∧ jacobiSym (2 * a : ℕ) 1299 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1299 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1299 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1300 (hp : Nat.Prime 1300) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1300 ∧ jacobiSym (2 * a : ℕ) 1300 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1300 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1300 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1301 (hp : Nat.Prime 1301) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1301 ∧ jacobiSym (2 * a : ℕ) 1301 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1301 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1301 = 1 :=
  ⟨12, by norm_num, by norm_num, jacobi_eq_one_of_sq 346 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 38 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 433 hp (by norm_num) (by norm_num)⟩
private theorem exists_1302 (hp : Nat.Prime 1302) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1302 ∧ jacobiSym (2 * a : ℕ) 1302 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1302 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1302 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1303 (hp : Nat.Prime 1303) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1303 ∧ jacobiSym (2 * a : ℕ) 1303 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1303 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1303 = 1 :=
  ⟨13, by norm_num, by norm_num, jacobi_eq_one_of_sq 491 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 407 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 602 hp (by norm_num) (by norm_num)⟩
private theorem exists_1304 (hp : Nat.Prime 1304) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1304 ∧ jacobiSym (2 * a : ℕ) 1304 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1304 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1304 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1305 (hp : Nat.Prime 1305) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1305 ∧ jacobiSym (2 * a : ℕ) 1305 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1305 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1305 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1306 (hp : Nat.Prime 1306) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1306 ∧ jacobiSym (2 * a : ℕ) 1306 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1306 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1306 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1307 (hp : Nat.Prime 1307) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1307 ∧ jacobiSym (2 * a : ℕ) 1307 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1307 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1307 = 1 :=
  ⟨8, by norm_num, by norm_num, jacobi_eq_one_of_sq 4 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 223 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 605 hp (by norm_num) (by norm_num)⟩
private theorem exists_1308 (hp : Nat.Prime 1308) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1308 ∧ jacobiSym (2 * a : ℕ) 1308 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1308 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1308 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1309 (hp : Nat.Prime 1309) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1309 ∧ jacobiSym (2 * a : ℕ) 1309 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1309 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1309 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1310 (hp : Nat.Prime 1310) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1310 ∧ jacobiSym (2 * a : ℕ) 1310 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1310 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1310 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1311 (hp : Nat.Prime 1311) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1311 ∧ jacobiSym (2 * a : ℕ) 1311 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1311 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1311 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1312 (hp : Nat.Prime 1312) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1312 ∧ jacobiSym (2 * a : ℕ) 1312 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1312 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1312 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1313 (hp : Nat.Prime 1313) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1313 ∧ jacobiSym (2 * a : ℕ) 1313 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1313 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1313 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1314 (hp : Nat.Prime 1314) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1314 ∧ jacobiSym (2 * a : ℕ) 1314 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1314 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1314 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1315 (hp : Nat.Prime 1315) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1315 ∧ jacobiSym (2 * a : ℕ) 1315 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1315 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1315 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1316 (hp : Nat.Prime 1316) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1316 ∧ jacobiSym (2 * a : ℕ) 1316 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1316 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1316 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1317 (hp : Nat.Prime 1317) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1317 ∧ jacobiSym (2 * a : ℕ) 1317 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1317 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1317 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1318 (hp : Nat.Prime 1318) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1318 ∧ jacobiSym (2 * a : ℕ) 1318 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1318 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1318 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1319 (hp : Nat.Prime 1319) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1319 ∧ jacobiSym (2 * a : ℕ) 1319 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1319 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1319 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 628 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 520 hp (by norm_num) (by norm_num)⟩
private theorem exists_1320 (hp : Nat.Prime 1320) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1320 ∧ jacobiSym (2 * a : ℕ) 1320 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1320 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1320 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1321 (hp : Nat.Prime 1321) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1321 ∧ jacobiSym (2 * a : ℕ) 1321 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1321 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1321 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 321 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 416 hp (by norm_num) (by norm_num)⟩
private theorem exists_1322 (hp : Nat.Prime 1322) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1322 ∧ jacobiSym (2 * a : ℕ) 1322 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1322 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1322 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1323 (hp : Nat.Prime 1323) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1323 ∧ jacobiSym (2 * a : ℕ) 1323 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1323 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1323 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1324 (hp : Nat.Prime 1324) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1324 ∧ jacobiSym (2 * a : ℕ) 1324 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1324 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1324 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1325 (hp : Nat.Prime 1325) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1325 ∧ jacobiSym (2 * a : ℕ) 1325 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1325 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1325 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1326 (hp : Nat.Prime 1326) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1326 ∧ jacobiSym (2 * a : ℕ) 1326 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1326 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1326 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1327 (hp : Nat.Prime 1327) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1327 ∧ jacobiSym (2 * a : ℕ) 1327 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1327 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1327 = 1 :=
  ⟨4, by norm_num, by norm_num, jacobi_eq_one_of_sq 510 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 544 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 584 hp (by norm_num) (by norm_num)⟩
private theorem exists_1328 (hp : Nat.Prime 1328) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1328 ∧ jacobiSym (2 * a : ℕ) 1328 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1328 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1328 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1329 (hp : Nat.Prime 1329) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1329 ∧ jacobiSym (2 * a : ℕ) 1329 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1329 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1329 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1330 (hp : Nat.Prime 1330) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1330 ∧ jacobiSym (2 * a : ℕ) 1330 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1330 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1330 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1331 (hp : Nat.Prime 1331) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1331 ∧ jacobiSym (2 * a : ℕ) 1331 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1331 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1331 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1332 (hp : Nat.Prime 1332) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1332 ∧ jacobiSym (2 * a : ℕ) 1332 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1332 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1332 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1333 (hp : Nat.Prime 1333) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1333 ∧ jacobiSym (2 * a : ℕ) 1333 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1333 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1333 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1334 (hp : Nat.Prime 1334) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1334 ∧ jacobiSym (2 * a : ℕ) 1334 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1334 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1334 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1335 (hp : Nat.Prime 1335) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1335 ∧ jacobiSym (2 * a : ℕ) 1335 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1335 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1335 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1336 (hp : Nat.Prime 1336) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1336 ∧ jacobiSym (2 * a : ℕ) 1336 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1336 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1336 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1337 (hp : Nat.Prime 1337) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1337 ∧ jacobiSym (2 * a : ℕ) 1337 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1337 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1337 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1338 (hp : Nat.Prime 1338) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1338 ∧ jacobiSym (2 * a : ℕ) 1338 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1338 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1338 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1339 (hp : Nat.Prime 1339) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1339 ∧ jacobiSym (2 * a : ℕ) 1339 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1339 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1339 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1340 (hp : Nat.Prime 1340) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1340 ∧ jacobiSym (2 * a : ℕ) 1340 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1340 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1340 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1341 (hp : Nat.Prime 1341) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1341 ∧ jacobiSym (2 * a : ℕ) 1341 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1341 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1341 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1342 (hp : Nat.Prime 1342) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1342 ∧ jacobiSym (2 * a : ℕ) 1342 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1342 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1342 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1343 (hp : Nat.Prime 1343) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1343 ∧ jacobiSym (2 * a : ℕ) 1343 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1343 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1343 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1344 (hp : Nat.Prime 1344) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1344 ∧ jacobiSym (2 * a : ℕ) 1344 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1344 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1344 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1345 (hp : Nat.Prime 1345) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1345 ∧ jacobiSym (2 * a : ℕ) 1345 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1345 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1345 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1346 (hp : Nat.Prime 1346) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1346 ∧ jacobiSym (2 * a : ℕ) 1346 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1346 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1346 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1347 (hp : Nat.Prime 1347) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1347 ∧ jacobiSym (2 * a : ℕ) 1347 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1347 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1347 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1348 (hp : Nat.Prime 1348) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1348 ∧ jacobiSym (2 * a : ℕ) 1348 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1348 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1348 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1349 (hp : Nat.Prime 1349) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1349 ∧ jacobiSym (2 * a : ℕ) 1349 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1349 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1349 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1350 (hp : Nat.Prime 1350) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1350 ∧ jacobiSym (2 * a : ℕ) 1350 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1350 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1350 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1351 (hp : Nat.Prime 1351) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1351 ∧ jacobiSym (2 * a : ℕ) 1351 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1351 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1351 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1352 (hp : Nat.Prime 1352) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1352 ∧ jacobiSym (2 * a : ℕ) 1352 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1352 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1352 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1353 (hp : Nat.Prime 1353) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1353 ∧ jacobiSym (2 * a : ℕ) 1353 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1353 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1353 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1354 (hp : Nat.Prime 1354) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1354 ∧ jacobiSym (2 * a : ℕ) 1354 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1354 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1354 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1355 (hp : Nat.Prime 1355) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1355 ∧ jacobiSym (2 * a : ℕ) 1355 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1355 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1355 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1356 (hp : Nat.Prime 1356) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1356 ∧ jacobiSym (2 * a : ℕ) 1356 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1356 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1356 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1357 (hp : Nat.Prime 1357) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1357 ∧ jacobiSym (2 * a : ℕ) 1357 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1357 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1357 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1358 (hp : Nat.Prime 1358) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1358 ∧ jacobiSym (2 * a : ℕ) 1358 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1358 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1358 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1359 (hp : Nat.Prime 1359) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1359 ∧ jacobiSym (2 * a : ℕ) 1359 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1359 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1359 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1360 (hp : Nat.Prime 1360) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1360 ∧ jacobiSym (2 * a : ℕ) 1360 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1360 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1360 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1361 (hp : Nat.Prime 1361) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1361 ∧ jacobiSym (2 * a : ℕ) 1361 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1361 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1361 = 1 :=
  ⟨9, by norm_num, by norm_num, jacobi_eq_one_of_sq 625 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 660 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 394 hp (by norm_num) (by norm_num)⟩
private theorem exists_1362 (hp : Nat.Prime 1362) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1362 ∧ jacobiSym (2 * a : ℕ) 1362 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1362 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1362 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1363 (hp : Nat.Prime 1363) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1363 ∧ jacobiSym (2 * a : ℕ) 1363 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1363 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1363 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1364 (hp : Nat.Prime 1364) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1364 ∧ jacobiSym (2 * a : ℕ) 1364 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1364 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1364 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1365 (hp : Nat.Prime 1365) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1365 ∧ jacobiSym (2 * a : ℕ) 1365 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1365 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1365 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1366 (hp : Nat.Prime 1366) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1366 ∧ jacobiSym (2 * a : ℕ) 1366 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1366 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1366 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1367 (hp : Nat.Prime 1367) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1367 ∧ jacobiSym (2 * a : ℕ) 1367 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1367 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1367 = 1 :=
  ⟨24, by norm_num, by norm_num, jacobi_eq_one_of_sq 231 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 376 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 498 hp (by norm_num) (by norm_num)⟩
private theorem exists_1368 (hp : Nat.Prime 1368) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1368 ∧ jacobiSym (2 * a : ℕ) 1368 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1368 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1368 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1369 (hp : Nat.Prime 1369) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1369 ∧ jacobiSym (2 * a : ℕ) 1369 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1369 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1369 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1370 (hp : Nat.Prime 1370) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1370 ∧ jacobiSym (2 * a : ℕ) 1370 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1370 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1370 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1371 (hp : Nat.Prime 1371) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1371 ∧ jacobiSym (2 * a : ℕ) 1371 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1371 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1371 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1372 (hp : Nat.Prime 1372) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1372 ∧ jacobiSym (2 * a : ℕ) 1372 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1372 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1372 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1373 (hp : Nat.Prime 1373) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1373 ∧ jacobiSym (2 * a : ℕ) 1373 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1373 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1373 = 1 :=
  ⟨5, by norm_num, by norm_num, jacobi_eq_one_of_sq 243 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 83 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 123 hp (by norm_num) (by norm_num)⟩
private theorem exists_1374 (hp : Nat.Prime 1374) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1374 ∧ jacobiSym (2 * a : ℕ) 1374 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1374 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1374 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1375 (hp : Nat.Prime 1375) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1375 ∧ jacobiSym (2 * a : ℕ) 1375 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1375 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1375 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1376 (hp : Nat.Prime 1376) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1376 ∧ jacobiSym (2 * a : ℕ) 1376 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1376 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1376 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1377 (hp : Nat.Prime 1377) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1377 ∧ jacobiSym (2 * a : ℕ) 1377 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1377 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1377 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1378 (hp : Nat.Prime 1378) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1378 ∧ jacobiSym (2 * a : ℕ) 1378 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1378 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1378 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1379 (hp : Nat.Prime 1379) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1379 ∧ jacobiSym (2 * a : ℕ) 1379 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1379 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1379 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1380 (hp : Nat.Prime 1380) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1380 ∧ jacobiSym (2 * a : ℕ) 1380 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1380 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1380 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1381 (hp : Nat.Prime 1381) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1381 ∧ jacobiSym (2 * a : ℕ) 1381 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1381 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1381 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 134 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 162 hp (by norm_num) (by norm_num)⟩
private theorem exists_1382 (hp : Nat.Prime 1382) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1382 ∧ jacobiSym (2 * a : ℕ) 1382 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1382 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1382 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1383 (hp : Nat.Prime 1383) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1383 ∧ jacobiSym (2 * a : ℕ) 1383 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1383 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1383 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1384 (hp : Nat.Prime 1384) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1384 ∧ jacobiSym (2 * a : ℕ) 1384 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1384 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1384 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1385 (hp : Nat.Prime 1385) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1385 ∧ jacobiSym (2 * a : ℕ) 1385 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1385 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1385 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1386 (hp : Nat.Prime 1386) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1386 ∧ jacobiSym (2 * a : ℕ) 1386 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1386 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1386 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1387 (hp : Nat.Prime 1387) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1387 ∧ jacobiSym (2 * a : ℕ) 1387 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1387 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1387 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1388 (hp : Nat.Prime 1388) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1388 ∧ jacobiSym (2 * a : ℕ) 1388 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1388 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1388 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1389 (hp : Nat.Prime 1389) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1389 ∧ jacobiSym (2 * a : ℕ) 1389 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1389 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1389 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1390 (hp : Nat.Prime 1390) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1390 ∧ jacobiSym (2 * a : ℕ) 1390 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1390 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1390 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1391 (hp : Nat.Prime 1391) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1391 ∧ jacobiSym (2 * a : ℕ) 1391 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1391 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1391 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1392 (hp : Nat.Prime 1392) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1392 ∧ jacobiSym (2 * a : ℕ) 1392 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1392 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1392 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1393 (hp : Nat.Prime 1393) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1393 ∧ jacobiSym (2 * a : ℕ) 1393 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1393 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1393 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1394 (hp : Nat.Prime 1394) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1394 ∧ jacobiSym (2 * a : ℕ) 1394 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1394 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1394 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1395 (hp : Nat.Prime 1395) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1395 ∧ jacobiSym (2 * a : ℕ) 1395 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1395 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1395 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1396 (hp : Nat.Prime 1396) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1396 ∧ jacobiSym (2 * a : ℕ) 1396 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1396 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1396 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1397 (hp : Nat.Prime 1397) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1397 ∧ jacobiSym (2 * a : ℕ) 1397 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1397 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1397 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1398 (hp : Nat.Prime 1398) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1398 ∧ jacobiSym (2 * a : ℕ) 1398 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1398 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1398 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1399 (hp : Nat.Prime 1399) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1399 ∧ jacobiSym (2 * a : ℕ) 1399 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1399 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1399 = 1 :=
  ⟨9, by norm_num, by norm_num, jacobi_eq_one_of_sq 551 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 517 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 304 hp (by norm_num) (by norm_num)⟩
private theorem exists_1400 (hp : Nat.Prime 1400) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1400 ∧ jacobiSym (2 * a : ℕ) 1400 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1400 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1400 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1401 (hp : Nat.Prime 1401) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1401 ∧ jacobiSym (2 * a : ℕ) 1401 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1401 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1401 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1402 (hp : Nat.Prime 1402) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1402 ∧ jacobiSym (2 * a : ℕ) 1402 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1402 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1402 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1403 (hp : Nat.Prime 1403) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1403 ∧ jacobiSym (2 * a : ℕ) 1403 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1403 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1403 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1404 (hp : Nat.Prime 1404) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1404 ∧ jacobiSym (2 * a : ℕ) 1404 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1404 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1404 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1405 (hp : Nat.Prime 1405) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1405 ∧ jacobiSym (2 * a : ℕ) 1405 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1405 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1405 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1406 (hp : Nat.Prime 1406) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1406 ∧ jacobiSym (2 * a : ℕ) 1406 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1406 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1406 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1407 (hp : Nat.Prime 1407) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1407 ∧ jacobiSym (2 * a : ℕ) 1407 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1407 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1407 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1408 (hp : Nat.Prime 1408) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1408 ∧ jacobiSym (2 * a : ℕ) 1408 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1408 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1408 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1409 (hp : Nat.Prime 1409) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1409 ∧ jacobiSym (2 * a : ℕ) 1409 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1409 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1409 = 1 :=
  ⟨10, by norm_num, by norm_num, jacobi_eq_one_of_sq 498 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 252 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 366 hp (by norm_num) (by norm_num)⟩
private theorem exists_1410 (hp : Nat.Prime 1410) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1410 ∧ jacobiSym (2 * a : ℕ) 1410 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1410 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1410 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1411 (hp : Nat.Prime 1411) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1411 ∧ jacobiSym (2 * a : ℕ) 1411 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1411 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1411 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1412 (hp : Nat.Prime 1412) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1412 ∧ jacobiSym (2 * a : ℕ) 1412 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1412 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1412 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1413 (hp : Nat.Prime 1413) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1413 ∧ jacobiSym (2 * a : ℕ) 1413 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1413 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1413 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1414 (hp : Nat.Prime 1414) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1414 ∧ jacobiSym (2 * a : ℕ) 1414 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1414 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1414 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1415 (hp : Nat.Prime 1415) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1415 ∧ jacobiSym (2 * a : ℕ) 1415 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1415 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1415 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1416 (hp : Nat.Prime 1416) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1416 ∧ jacobiSym (2 * a : ℕ) 1416 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1416 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1416 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1417 (hp : Nat.Prime 1417) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1417 ∧ jacobiSym (2 * a : ℕ) 1417 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1417 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1417 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1418 (hp : Nat.Prime 1418) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1418 ∧ jacobiSym (2 * a : ℕ) 1418 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1418 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1418 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1419 (hp : Nat.Prime 1419) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1419 ∧ jacobiSym (2 * a : ℕ) 1419 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1419 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1419 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1420 (hp : Nat.Prime 1420) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1420 ∧ jacobiSym (2 * a : ℕ) 1420 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1420 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1420 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1421 (hp : Nat.Prime 1421) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1421 ∧ jacobiSym (2 * a : ℕ) 1421 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1421 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1421 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1422 (hp : Nat.Prime 1422) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1422 ∧ jacobiSym (2 * a : ℕ) 1422 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1422 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1422 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1423 (hp : Nat.Prime 1423) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1423 ∧ jacobiSym (2 * a : ℕ) 1423 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1423 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1423 = 1 :=
  ⟨21, by norm_num, by norm_num, jacobi_eq_one_of_sq 415 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 170 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 278 hp (by norm_num) (by norm_num)⟩
private theorem exists_1424 (hp : Nat.Prime 1424) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1424 ∧ jacobiSym (2 * a : ℕ) 1424 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1424 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1424 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1425 (hp : Nat.Prime 1425) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1425 ∧ jacobiSym (2 * a : ℕ) 1425 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1425 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1425 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1426 (hp : Nat.Prime 1426) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1426 ∧ jacobiSym (2 * a : ℕ) 1426 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1426 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1426 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1427 (hp : Nat.Prime 1427) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1427 ∧ jacobiSym (2 * a : ℕ) 1427 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1427 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1427 = 1 :=
  ⟨18, by norm_num, by norm_num, jacobi_eq_one_of_sq 6 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 221 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 273 hp (by norm_num) (by norm_num)⟩
private theorem exists_1428 (hp : Nat.Prime 1428) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1428 ∧ jacobiSym (2 * a : ℕ) 1428 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1428 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1428 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1429 (hp : Nat.Prime 1429) : ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * 1429 ∧ jacobiSym (2 * a : ℕ) 1429 = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) 1429 = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) 1429 = 1 :=
  ⟨2, by norm_num, by norm_num, jacobi_eq_one_of_sq 2 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 553 hp (by norm_num) (by norm_num), jacobi_eq_one_of_sq 336 hp (by norm_num) (by norm_num)⟩
private theorem exists_block_829_848 (p : ℕ) (hlo : 829 ≤ p) (hhi : p ≤ 848) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_829 hp
  · exact exists_830 hp
  · exact exists_831 hp
  · exact exists_832 hp
  · exact exists_833 hp
  · exact exists_834 hp
  · exact exists_835 hp
  · exact exists_836 hp
  · exact exists_837 hp
  · exact exists_838 hp
  · exact exists_839 hp
  · exact exists_840 hp
  · exact exists_841 hp
  · exact exists_842 hp
  · exact exists_843 hp
  · exact exists_844 hp
  · exact exists_845 hp
  · exact exists_846 hp
  · exact exists_847 hp
  · exact exists_848 hp
private theorem exists_block_849_868 (p : ℕ) (hlo : 849 ≤ p) (hhi : p ≤ 868) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_849 hp
  · exact exists_850 hp
  · exact exists_851 hp
  · exact exists_852 hp
  · exact exists_853 hp
  · exact exists_854 hp
  · exact exists_855 hp
  · exact exists_856 hp
  · exact exists_857 hp
  · exact exists_858 hp
  · exact exists_859 hp
  · exact exists_860 hp
  · exact exists_861 hp
  · exact exists_862 hp
  · exact exists_863 hp
  · exact exists_864 hp
  · exact exists_865 hp
  · exact exists_866 hp
  · exact exists_867 hp
  · exact exists_868 hp
private theorem exists_block_869_888 (p : ℕ) (hlo : 869 ≤ p) (hhi : p ≤ 888) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_869 hp
  · exact exists_870 hp
  · exact exists_871 hp
  · exact exists_872 hp
  · exact exists_873 hp
  · exact exists_874 hp
  · exact exists_875 hp
  · exact exists_876 hp
  · exact exists_877 hp
  · exact exists_878 hp
  · exact exists_879 hp
  · exact exists_880 hp
  · exact exists_881 hp
  · exact exists_882 hp
  · exact exists_883 hp
  · exact exists_884 hp
  · exact exists_885 hp
  · exact exists_886 hp
  · exact exists_887 hp
  · exact exists_888 hp
private theorem exists_block_889_908 (p : ℕ) (hlo : 889 ≤ p) (hhi : p ≤ 908) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_889 hp
  · exact exists_890 hp
  · exact exists_891 hp
  · exact exists_892 hp
  · exact exists_893 hp
  · exact exists_894 hp
  · exact exists_895 hp
  · exact exists_896 hp
  · exact exists_897 hp
  · exact exists_898 hp
  · exact exists_899 hp
  · exact exists_900 hp
  · exact exists_901 hp
  · exact exists_902 hp
  · exact exists_903 hp
  · exact exists_904 hp
  · exact exists_905 hp
  · exact exists_906 hp
  · exact exists_907 hp
  · exact exists_908 hp
private theorem exists_block_909_928 (p : ℕ) (hlo : 909 ≤ p) (hhi : p ≤ 928) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_909 hp
  · exact exists_910 hp
  · exact exists_911 hp
  · exact exists_912 hp
  · exact exists_913 hp
  · exact exists_914 hp
  · exact exists_915 hp
  · exact exists_916 hp
  · exact exists_917 hp
  · exact exists_918 hp
  · exact exists_919 hp
  · exact exists_920 hp
  · exact exists_921 hp
  · exact exists_922 hp
  · exact exists_923 hp
  · exact exists_924 hp
  · exact exists_925 hp
  · exact exists_926 hp
  · exact exists_927 hp
  · exact exists_928 hp
private theorem exists_block_929_948 (p : ℕ) (hlo : 929 ≤ p) (hhi : p ≤ 948) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_929 hp
  · exact exists_930 hp
  · exact exists_931 hp
  · exact exists_932 hp
  · exact exists_933 hp
  · exact exists_934 hp
  · exact exists_935 hp
  · exact exists_936 hp
  · exact exists_937 hp
  · exact exists_938 hp
  · exact exists_939 hp
  · exact exists_940 hp
  · exact exists_941 hp
  · exact exists_942 hp
  · exact exists_943 hp
  · exact exists_944 hp
  · exact exists_945 hp
  · exact exists_946 hp
  · exact exists_947 hp
  · exact exists_948 hp
private theorem exists_block_949_968 (p : ℕ) (hlo : 949 ≤ p) (hhi : p ≤ 968) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_949 hp
  · exact exists_950 hp
  · exact exists_951 hp
  · exact exists_952 hp
  · exact exists_953 hp
  · exact exists_954 hp
  · exact exists_955 hp
  · exact exists_956 hp
  · exact exists_957 hp
  · exact exists_958 hp
  · exact exists_959 hp
  · exact exists_960 hp
  · exact exists_961 hp
  · exact exists_962 hp
  · exact exists_963 hp
  · exact exists_964 hp
  · exact exists_965 hp
  · exact exists_966 hp
  · exact exists_967 hp
  · exact exists_968 hp
private theorem exists_block_969_988 (p : ℕ) (hlo : 969 ≤ p) (hhi : p ≤ 988) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_969 hp
  · exact exists_970 hp
  · exact exists_971 hp
  · exact exists_972 hp
  · exact exists_973 hp
  · exact exists_974 hp
  · exact exists_975 hp
  · exact exists_976 hp
  · exact exists_977 hp
  · exact exists_978 hp
  · exact exists_979 hp
  · exact exists_980 hp
  · exact exists_981 hp
  · exact exists_982 hp
  · exact exists_983 hp
  · exact exists_984 hp
  · exact exists_985 hp
  · exact exists_986 hp
  · exact exists_987 hp
  · exact exists_988 hp
private theorem exists_block_989_1008 (p : ℕ) (hlo : 989 ≤ p) (hhi : p ≤ 1008) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_989 hp
  · exact exists_990 hp
  · exact exists_991 hp
  · exact exists_992 hp
  · exact exists_993 hp
  · exact exists_994 hp
  · exact exists_995 hp
  · exact exists_996 hp
  · exact exists_997 hp
  · exact exists_998 hp
  · exact exists_999 hp
  · exact exists_1000 hp
  · exact exists_1001 hp
  · exact exists_1002 hp
  · exact exists_1003 hp
  · exact exists_1004 hp
  · exact exists_1005 hp
  · exact exists_1006 hp
  · exact exists_1007 hp
  · exact exists_1008 hp
private theorem exists_block_1009_1028 (p : ℕ) (hlo : 1009 ≤ p) (hhi : p ≤ 1028) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1009 hp
  · exact exists_1010 hp
  · exact exists_1011 hp
  · exact exists_1012 hp
  · exact exists_1013 hp
  · exact exists_1014 hp
  · exact exists_1015 hp
  · exact exists_1016 hp
  · exact exists_1017 hp
  · exact exists_1018 hp
  · exact exists_1019 hp
  · exact exists_1020 hp
  · exact exists_1021 hp
  · exact exists_1022 hp
  · exact exists_1023 hp
  · exact exists_1024 hp
  · exact exists_1025 hp
  · exact exists_1026 hp
  · exact exists_1027 hp
  · exact exists_1028 hp
private theorem exists_block_1029_1048 (p : ℕ) (hlo : 1029 ≤ p) (hhi : p ≤ 1048) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1029 hp
  · exact exists_1030 hp
  · exact exists_1031 hp
  · exact exists_1032 hp
  · exact exists_1033 hp
  · exact exists_1034 hp
  · exact exists_1035 hp
  · exact exists_1036 hp
  · exact exists_1037 hp
  · exact exists_1038 hp
  · exact exists_1039 hp
  · exact exists_1040 hp
  · exact exists_1041 hp
  · exact exists_1042 hp
  · exact exists_1043 hp
  · exact exists_1044 hp
  · exact exists_1045 hp
  · exact exists_1046 hp
  · exact exists_1047 hp
  · exact exists_1048 hp
private theorem exists_block_1049_1068 (p : ℕ) (hlo : 1049 ≤ p) (hhi : p ≤ 1068) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1049 hp
  · exact exists_1050 hp
  · exact exists_1051 hp
  · exact exists_1052 hp
  · exact exists_1053 hp
  · exact exists_1054 hp
  · exact exists_1055 hp
  · exact exists_1056 hp
  · exact exists_1057 hp
  · exact exists_1058 hp
  · exact exists_1059 hp
  · exact exists_1060 hp
  · exact exists_1061 hp
  · exact exists_1062 hp
  · exact exists_1063 hp
  · exact exists_1064 hp
  · exact exists_1065 hp
  · exact exists_1066 hp
  · exact exists_1067 hp
  · exact exists_1068 hp
private theorem exists_block_1069_1088 (p : ℕ) (hlo : 1069 ≤ p) (hhi : p ≤ 1088) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1069 hp
  · exact exists_1070 hp
  · exact exists_1071 hp
  · exact exists_1072 hp
  · exact exists_1073 hp
  · exact exists_1074 hp
  · exact exists_1075 hp
  · exact exists_1076 hp
  · exact exists_1077 hp
  · exact exists_1078 hp
  · exact exists_1079 hp
  · exact exists_1080 hp
  · exact exists_1081 hp
  · exact exists_1082 hp
  · exact exists_1083 hp
  · exact exists_1084 hp
  · exact exists_1085 hp
  · exact exists_1086 hp
  · exact exists_1087 hp
  · exact exists_1088 hp
private theorem exists_block_1089_1108 (p : ℕ) (hlo : 1089 ≤ p) (hhi : p ≤ 1108) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1089 hp
  · exact exists_1090 hp
  · exact exists_1091 hp
  · exact exists_1092 hp
  · exact exists_1093 hp
  · exact exists_1094 hp
  · exact exists_1095 hp
  · exact exists_1096 hp
  · exact exists_1097 hp
  · exact exists_1098 hp
  · exact exists_1099 hp
  · exact exists_1100 hp
  · exact exists_1101 hp
  · exact exists_1102 hp
  · exact exists_1103 hp
  · exact exists_1104 hp
  · exact exists_1105 hp
  · exact exists_1106 hp
  · exact exists_1107 hp
  · exact exists_1108 hp
private theorem exists_block_1109_1128 (p : ℕ) (hlo : 1109 ≤ p) (hhi : p ≤ 1128) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1109 hp
  · exact exists_1110 hp
  · exact exists_1111 hp
  · exact exists_1112 hp
  · exact exists_1113 hp
  · exact exists_1114 hp
  · exact exists_1115 hp
  · exact exists_1116 hp
  · exact exists_1117 hp
  · exact exists_1118 hp
  · exact exists_1119 hp
  · exact exists_1120 hp
  · exact exists_1121 hp
  · exact exists_1122 hp
  · exact exists_1123 hp
  · exact exists_1124 hp
  · exact exists_1125 hp
  · exact exists_1126 hp
  · exact exists_1127 hp
  · exact exists_1128 hp
private theorem exists_block_1129_1148 (p : ℕ) (hlo : 1129 ≤ p) (hhi : p ≤ 1148) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1129 hp
  · exact exists_1130 hp
  · exact exists_1131 hp
  · exact exists_1132 hp
  · exact exists_1133 hp
  · exact exists_1134 hp
  · exact exists_1135 hp
  · exact exists_1136 hp
  · exact exists_1137 hp
  · exact exists_1138 hp
  · exact exists_1139 hp
  · exact exists_1140 hp
  · exact exists_1141 hp
  · exact exists_1142 hp
  · exact exists_1143 hp
  · exact exists_1144 hp
  · exact exists_1145 hp
  · exact exists_1146 hp
  · exact exists_1147 hp
  · exact exists_1148 hp
private theorem exists_block_1149_1168 (p : ℕ) (hlo : 1149 ≤ p) (hhi : p ≤ 1168) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1149 hp
  · exact exists_1150 hp
  · exact exists_1151 hp
  · exact exists_1152 hp
  · exact exists_1153 hp
  · exact exists_1154 hp
  · exact exists_1155 hp
  · exact exists_1156 hp
  · exact exists_1157 hp
  · exact exists_1158 hp
  · exact exists_1159 hp
  · exact exists_1160 hp
  · exact exists_1161 hp
  · exact exists_1162 hp
  · exact exists_1163 hp
  · exact exists_1164 hp
  · exact exists_1165 hp
  · exact exists_1166 hp
  · exact exists_1167 hp
  · exact exists_1168 hp
private theorem exists_block_1169_1188 (p : ℕ) (hlo : 1169 ≤ p) (hhi : p ≤ 1188) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1169 hp
  · exact exists_1170 hp
  · exact exists_1171 hp
  · exact exists_1172 hp
  · exact exists_1173 hp
  · exact exists_1174 hp
  · exact exists_1175 hp
  · exact exists_1176 hp
  · exact exists_1177 hp
  · exact exists_1178 hp
  · exact exists_1179 hp
  · exact exists_1180 hp
  · exact exists_1181 hp
  · exact exists_1182 hp
  · exact exists_1183 hp
  · exact exists_1184 hp
  · exact exists_1185 hp
  · exact exists_1186 hp
  · exact exists_1187 hp
  · exact exists_1188 hp
private theorem exists_block_1189_1208 (p : ℕ) (hlo : 1189 ≤ p) (hhi : p ≤ 1208) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1189 hp
  · exact exists_1190 hp
  · exact exists_1191 hp
  · exact exists_1192 hp
  · exact exists_1193 hp
  · exact exists_1194 hp
  · exact exists_1195 hp
  · exact exists_1196 hp
  · exact exists_1197 hp
  · exact exists_1198 hp
  · exact exists_1199 hp
  · exact exists_1200 hp
  · exact exists_1201 hp
  · exact exists_1202 hp
  · exact exists_1203 hp
  · exact exists_1204 hp
  · exact exists_1205 hp
  · exact exists_1206 hp
  · exact exists_1207 hp
  · exact exists_1208 hp
private theorem exists_block_1209_1228 (p : ℕ) (hlo : 1209 ≤ p) (hhi : p ≤ 1228) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1209 hp
  · exact exists_1210 hp
  · exact exists_1211 hp
  · exact exists_1212 hp
  · exact exists_1213 hp
  · exact exists_1214 hp
  · exact exists_1215 hp
  · exact exists_1216 hp
  · exact exists_1217 hp
  · exact exists_1218 hp
  · exact exists_1219 hp
  · exact exists_1220 hp
  · exact exists_1221 hp
  · exact exists_1222 hp
  · exact exists_1223 hp
  · exact exists_1224 hp
  · exact exists_1225 hp
  · exact exists_1226 hp
  · exact exists_1227 hp
  · exact exists_1228 hp
private theorem exists_block_1229_1248 (p : ℕ) (hlo : 1229 ≤ p) (hhi : p ≤ 1248) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1229 hp
  · exact exists_1230 hp
  · exact exists_1231 hp
  · exact exists_1232 hp
  · exact exists_1233 hp
  · exact exists_1234 hp
  · exact exists_1235 hp
  · exact exists_1236 hp
  · exact exists_1237 hp
  · exact exists_1238 hp
  · exact exists_1239 hp
  · exact exists_1240 hp
  · exact exists_1241 hp
  · exact exists_1242 hp
  · exact exists_1243 hp
  · exact exists_1244 hp
  · exact exists_1245 hp
  · exact exists_1246 hp
  · exact exists_1247 hp
  · exact exists_1248 hp
private theorem exists_block_1249_1268 (p : ℕ) (hlo : 1249 ≤ p) (hhi : p ≤ 1268) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1249 hp
  · exact exists_1250 hp
  · exact exists_1251 hp
  · exact exists_1252 hp
  · exact exists_1253 hp
  · exact exists_1254 hp
  · exact exists_1255 hp
  · exact exists_1256 hp
  · exact exists_1257 hp
  · exact exists_1258 hp
  · exact exists_1259 hp
  · exact exists_1260 hp
  · exact exists_1261 hp
  · exact exists_1262 hp
  · exact exists_1263 hp
  · exact exists_1264 hp
  · exact exists_1265 hp
  · exact exists_1266 hp
  · exact exists_1267 hp
  · exact exists_1268 hp
private theorem exists_block_1269_1288 (p : ℕ) (hlo : 1269 ≤ p) (hhi : p ≤ 1288) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1269 hp
  · exact exists_1270 hp
  · exact exists_1271 hp
  · exact exists_1272 hp
  · exact exists_1273 hp
  · exact exists_1274 hp
  · exact exists_1275 hp
  · exact exists_1276 hp
  · exact exists_1277 hp
  · exact exists_1278 hp
  · exact exists_1279 hp
  · exact exists_1280 hp
  · exact exists_1281 hp
  · exact exists_1282 hp
  · exact exists_1283 hp
  · exact exists_1284 hp
  · exact exists_1285 hp
  · exact exists_1286 hp
  · exact exists_1287 hp
  · exact exists_1288 hp
private theorem exists_block_1289_1308 (p : ℕ) (hlo : 1289 ≤ p) (hhi : p ≤ 1308) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1289 hp
  · exact exists_1290 hp
  · exact exists_1291 hp
  · exact exists_1292 hp
  · exact exists_1293 hp
  · exact exists_1294 hp
  · exact exists_1295 hp
  · exact exists_1296 hp
  · exact exists_1297 hp
  · exact exists_1298 hp
  · exact exists_1299 hp
  · exact exists_1300 hp
  · exact exists_1301 hp
  · exact exists_1302 hp
  · exact exists_1303 hp
  · exact exists_1304 hp
  · exact exists_1305 hp
  · exact exists_1306 hp
  · exact exists_1307 hp
  · exact exists_1308 hp
private theorem exists_block_1309_1328 (p : ℕ) (hlo : 1309 ≤ p) (hhi : p ≤ 1328) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1309 hp
  · exact exists_1310 hp
  · exact exists_1311 hp
  · exact exists_1312 hp
  · exact exists_1313 hp
  · exact exists_1314 hp
  · exact exists_1315 hp
  · exact exists_1316 hp
  · exact exists_1317 hp
  · exact exists_1318 hp
  · exact exists_1319 hp
  · exact exists_1320 hp
  · exact exists_1321 hp
  · exact exists_1322 hp
  · exact exists_1323 hp
  · exact exists_1324 hp
  · exact exists_1325 hp
  · exact exists_1326 hp
  · exact exists_1327 hp
  · exact exists_1328 hp
private theorem exists_block_1329_1348 (p : ℕ) (hlo : 1329 ≤ p) (hhi : p ≤ 1348) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1329 hp
  · exact exists_1330 hp
  · exact exists_1331 hp
  · exact exists_1332 hp
  · exact exists_1333 hp
  · exact exists_1334 hp
  · exact exists_1335 hp
  · exact exists_1336 hp
  · exact exists_1337 hp
  · exact exists_1338 hp
  · exact exists_1339 hp
  · exact exists_1340 hp
  · exact exists_1341 hp
  · exact exists_1342 hp
  · exact exists_1343 hp
  · exact exists_1344 hp
  · exact exists_1345 hp
  · exact exists_1346 hp
  · exact exists_1347 hp
  · exact exists_1348 hp
private theorem exists_block_1349_1368 (p : ℕ) (hlo : 1349 ≤ p) (hhi : p ≤ 1368) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1349 hp
  · exact exists_1350 hp
  · exact exists_1351 hp
  · exact exists_1352 hp
  · exact exists_1353 hp
  · exact exists_1354 hp
  · exact exists_1355 hp
  · exact exists_1356 hp
  · exact exists_1357 hp
  · exact exists_1358 hp
  · exact exists_1359 hp
  · exact exists_1360 hp
  · exact exists_1361 hp
  · exact exists_1362 hp
  · exact exists_1363 hp
  · exact exists_1364 hp
  · exact exists_1365 hp
  · exact exists_1366 hp
  · exact exists_1367 hp
  · exact exists_1368 hp
private theorem exists_block_1369_1388 (p : ℕ) (hlo : 1369 ≤ p) (hhi : p ≤ 1388) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1369 hp
  · exact exists_1370 hp
  · exact exists_1371 hp
  · exact exists_1372 hp
  · exact exists_1373 hp
  · exact exists_1374 hp
  · exact exists_1375 hp
  · exact exists_1376 hp
  · exact exists_1377 hp
  · exact exists_1378 hp
  · exact exists_1379 hp
  · exact exists_1380 hp
  · exact exists_1381 hp
  · exact exists_1382 hp
  · exact exists_1383 hp
  · exact exists_1384 hp
  · exact exists_1385 hp
  · exact exists_1386 hp
  · exact exists_1387 hp
  · exact exists_1388 hp
private theorem exists_block_1389_1408 (p : ℕ) (hlo : 1389 ≤ p) (hhi : p ≤ 1408) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1389 hp
  · exact exists_1390 hp
  · exact exists_1391 hp
  · exact exists_1392 hp
  · exact exists_1393 hp
  · exact exists_1394 hp
  · exact exists_1395 hp
  · exact exists_1396 hp
  · exact exists_1397 hp
  · exact exists_1398 hp
  · exact exists_1399 hp
  · exact exists_1400 hp
  · exact exists_1401 hp
  · exact exists_1402 hp
  · exact exists_1403 hp
  · exact exists_1404 hp
  · exact exists_1405 hp
  · exact exists_1406 hp
  · exact exists_1407 hp
  · exact exists_1408 hp
private theorem exists_block_1409_1428 (p : ℕ) (hlo : 1409 ≤ p) (hhi : p ≤ 1428) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1409 hp
  · exact exists_1410 hp
  · exact exists_1411 hp
  · exact exists_1412 hp
  · exact exists_1413 hp
  · exact exists_1414 hp
  · exact exists_1415 hp
  · exact exists_1416 hp
  · exact exists_1417 hp
  · exact exists_1418 hp
  · exact exists_1419 hp
  · exact exists_1420 hp
  · exact exists_1421 hp
  · exact exists_1422 hp
  · exact exists_1423 hp
  · exact exists_1424 hp
  · exact exists_1425 hp
  · exact exists_1426 hp
  · exact exists_1427 hp
  · exact exists_1428 hp
private theorem exists_block_1429_1429 (p : ℕ) (hlo : 1429 ≤ p) (hhi : p ≤ 1429) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  interval_cases p
  · exact exists_1429 hp

private theorem exists_of_range (p : ℕ) (hlo : 829 ≤ p) (hN : p ≤ 1429) (hp : Nat.Prime p) :
    ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1 := by
  rcases Nat.lt_or_ge p 849 with h849 | h849
  · exact exists_block_829_848 p hlo (Nat.lt_succ_iff.mp h849) hp
  rcases Nat.lt_or_ge p 869 with h869 | h869
  · exact exists_block_849_868 p h849 (Nat.lt_succ_iff.mp h869) hp
  rcases Nat.lt_or_ge p 889 with h889 | h889
  · exact exists_block_869_888 p h869 (Nat.lt_succ_iff.mp h889) hp
  rcases Nat.lt_or_ge p 909 with h909 | h909
  · exact exists_block_889_908 p h889 (Nat.lt_succ_iff.mp h909) hp
  rcases Nat.lt_or_ge p 929 with h929 | h929
  · exact exists_block_909_928 p h909 (Nat.lt_succ_iff.mp h929) hp
  rcases Nat.lt_or_ge p 949 with h949 | h949
  · exact exists_block_929_948 p h929 (Nat.lt_succ_iff.mp h949) hp
  rcases Nat.lt_or_ge p 969 with h969 | h969
  · exact exists_block_949_968 p h949 (Nat.lt_succ_iff.mp h969) hp
  rcases Nat.lt_or_ge p 989 with h989 | h989
  · exact exists_block_969_988 p h969 (Nat.lt_succ_iff.mp h989) hp
  rcases Nat.lt_or_ge p 1009 with h1009 | h1009
  · exact exists_block_989_1008 p h989 (Nat.lt_succ_iff.mp h1009) hp
  rcases Nat.lt_or_ge p 1029 with h1029 | h1029
  · exact exists_block_1009_1028 p h1009 (Nat.lt_succ_iff.mp h1029) hp
  rcases Nat.lt_or_ge p 1049 with h1049 | h1049
  · exact exists_block_1029_1048 p h1029 (Nat.lt_succ_iff.mp h1049) hp
  rcases Nat.lt_or_ge p 1069 with h1069 | h1069
  · exact exists_block_1049_1068 p h1049 (Nat.lt_succ_iff.mp h1069) hp
  rcases Nat.lt_or_ge p 1089 with h1089 | h1089
  · exact exists_block_1069_1088 p h1069 (Nat.lt_succ_iff.mp h1089) hp
  rcases Nat.lt_or_ge p 1109 with h1109 | h1109
  · exact exists_block_1089_1108 p h1089 (Nat.lt_succ_iff.mp h1109) hp
  rcases Nat.lt_or_ge p 1129 with h1129 | h1129
  · exact exists_block_1109_1128 p h1109 (Nat.lt_succ_iff.mp h1129) hp
  rcases Nat.lt_or_ge p 1149 with h1149 | h1149
  · exact exists_block_1129_1148 p h1129 (Nat.lt_succ_iff.mp h1149) hp
  rcases Nat.lt_or_ge p 1169 with h1169 | h1169
  · exact exists_block_1149_1168 p h1149 (Nat.lt_succ_iff.mp h1169) hp
  rcases Nat.lt_or_ge p 1189 with h1189 | h1189
  · exact exists_block_1169_1188 p h1169 (Nat.lt_succ_iff.mp h1189) hp
  rcases Nat.lt_or_ge p 1209 with h1209 | h1209
  · exact exists_block_1189_1208 p h1189 (Nat.lt_succ_iff.mp h1209) hp
  rcases Nat.lt_or_ge p 1229 with h1229 | h1229
  · exact exists_block_1209_1228 p h1209 (Nat.lt_succ_iff.mp h1229) hp
  rcases Nat.lt_or_ge p 1249 with h1249 | h1249
  · exact exists_block_1229_1248 p h1229 (Nat.lt_succ_iff.mp h1249) hp
  rcases Nat.lt_or_ge p 1269 with h1269 | h1269
  · exact exists_block_1249_1268 p h1249 (Nat.lt_succ_iff.mp h1269) hp
  rcases Nat.lt_or_ge p 1289 with h1289 | h1289
  · exact exists_block_1269_1288 p h1269 (Nat.lt_succ_iff.mp h1289) hp
  rcases Nat.lt_or_ge p 1309 with h1309 | h1309
  · exact exists_block_1289_1308 p h1289 (Nat.lt_succ_iff.mp h1309) hp
  rcases Nat.lt_or_ge p 1329 with h1329 | h1329
  · exact exists_block_1309_1328 p h1309 (Nat.lt_succ_iff.mp h1329) hp
  rcases Nat.lt_or_ge p 1349 with h1349 | h1349
  · exact exists_block_1329_1348 p h1329 (Nat.lt_succ_iff.mp h1349) hp
  rcases Nat.lt_or_ge p 1369 with h1369 | h1369
  · exact exists_block_1349_1368 p h1349 (Nat.lt_succ_iff.mp h1369) hp
  rcases Nat.lt_or_ge p 1389 with h1389 | h1389
  · exact exists_block_1369_1388 p h1369 (Nat.lt_succ_iff.mp h1389) hp
  rcases Nat.lt_or_ge p 1409 with h1409 | h1409
  · exact exists_block_1389_1408 p h1389 (Nat.lt_succ_iff.mp h1409) hp
  rcases Nat.lt_or_ge p 1429 with h1429 | h1429
  · exact exists_block_1409_1428 p h1409 (Nat.lt_succ_iff.mp h1429) hp
  exact exists_block_1429_1429 p h1429 hN hp

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 828 < p → p ≤ 1429 → ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1429 < p → ∃ a : ℕ, 2 ≤ a ∧ a ^ 2 + 1 < 4 * p ∧ jacobiSym (2 * a : ℕ) p = 1 ∧ jacobiSym (a ^ 2 - 1 : ℕ) p = 1 ∧ jacobiSym (a ^ 2 + 1 : ℕ) p = 1

theorem H1_holds : H1 := by
  intro p hp h828 hN
  exact exists_of_range p (by omega) hN hp

theorem main : H1 → H2 → OMA.R_oeis_a344620_R2.H1 := by
  intro h1 h2 p hp h828
  rcases Nat.lt_or_ge 1429 p with h | h
  · exact h2 p hp h
  · exact h1 p hp h828 h

end OMA.R_oeis_a344620_R2_H1_R1
