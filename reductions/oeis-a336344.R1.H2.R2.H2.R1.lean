import OMAReductions.R_oeis_a336344_R1_H2_R2
import Mathlib

-- Reduction oeis-a336344.R1.H2.R2.H2.R1 of step oeis-a336344.R1.H2.R2.H2
-- Credit: @josephabickel

/-!
# An affine witness for the class n ≡ 30 (mod 256) in A336344

The assigned step asks for a coprime k ≤ n with cfLen (n^2) (k^2) = 2 * cfLen n k,
whenever n ≥ 71 lies in one of the listed residue classes. For the class
n ≡ 30 (mod 256) the linear choice n = 256t+30, k = 128t+19 (t ≥ 1) has
continued fractions n/k = [1; 1, 16t+1, 2, 1, 2] and
n^2/k^2 = [3; 1, 4t-1, 1, 1, 1, 10, t, 25, 1, 1, 2].
The parent lemmas terminal and prepend therefore settle this infinite family.
The remaining listed classes are split by modulus 256 versus 2048.
-/

namespace OMA.R_oeis_a336344_R1_H2_R2_H2_R1

open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

def H1 : Prop := ∀ n : ℕ, 71 ≤ n →
    (∃ w ∈ ([(256, 34), (256, 114), (256, 130), (256, 146), (256, 210), (256, 226), (256, 62), (256, 190)] : List (ℕ × ℕ)), n % w.1 = w.2) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

def H2 : Prop := ∀ n : ℕ, 71 ≤ n →
    (∃ w ∈ ([(2048, 10), (2048, 26), (2048, 274), (2048, 322), (2048, 354), (2048, 610), (2048, 650), (2048, 674), (2048, 762), (2048, 770), (2048, 890), (2048, 962), (2048, 1090), (2048, 1122), (2048, 1186), (2048, 1194), (2048, 1218), (2048, 1322), (2048, 1514), (2048, 1538), (2048, 1730), (2048, 1802), (2048, 38), (2048, 166), (2048, 358), (2048, 390), (2048, 486), (2048, 614), (2048, 1542), (2048, 1830), (2048, 1958), (2048, 158), (2048, 478), (2048, 510), (2048, 1022), (2048, 1374), (2048, 1438), (2048, 1534), (2048, 1694), (2048, 1918)] : List (ℕ × ℕ)), n % w.1 = w.2) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

lemma mem_split {w : ℕ × ℕ}
    (h : w ∈ ([(256, 34), (256, 114), (256, 130), (256, 146), (256, 210), (256, 226), (2048, 10), (2048, 26), (2048, 274), (2048, 322), (2048, 354), (2048, 610), (2048, 650), (2048, 674), (2048, 762), (2048, 770), (2048, 890), (2048, 962), (2048, 1090), (2048, 1122), (2048, 1186), (2048, 1194), (2048, 1218), (2048, 1322), (2048, 1514), (2048, 1538), (2048, 1730), (2048, 1802), (2048, 38), (2048, 166), (2048, 358), (2048, 390), (2048, 486), (2048, 614), (2048, 1542), (2048, 1830), (2048, 1958), (256, 30), (256, 62), (256, 190), (2048, 158), (2048, 478), (2048, 510), (2048, 1022), (2048, 1374), (2048, 1438), (2048, 1534), (2048, 1694), (2048, 1918)] : List (ℕ × ℕ))) :
    w = (256, 30) ∨
      w ∈ ([(256, 34), (256, 114), (256, 130), (256, 146), (256, 210), (256, 226), (256, 62), (256, 190)] : List (ℕ × ℕ)) ∨
      w ∈ ([(2048, 10), (2048, 26), (2048, 274), (2048, 322), (2048, 354), (2048, 610), (2048, 650), (2048, 674), (2048, 762), (2048, 770), (2048, 890), (2048, 962), (2048, 1090), (2048, 1122), (2048, 1186), (2048, 1194), (2048, 1218), (2048, 1322), (2048, 1514), (2048, 1538), (2048, 1730), (2048, 1802), (2048, 38), (2048, 166), (2048, 358), (2048, 390), (2048, 486), (2048, 614), (2048, 1542), (2048, 1830), (2048, 1958), (2048, 158), (2048, 478), (2048, 510), (2048, 1022), (2048, 1374), (2048, 1438), (2048, 1534), (2048, 1694), (2048, 1918)] : List (ℕ × ℕ)) := by
  decide +revert

set_option maxHeartbeats 8000000 in
lemma family30 (s : ℕ) :
    1 ≤ (128*s+147) ∧ (128*s+147) ≤ (256*s+286) ∧ Nat.gcd (256*s+286) (128*s+147) = 1 ∧
    cfLen ((256*s+286)^2) ((128*s+147)^2) = 2 * cfLen (256*s+286) (128*s+147) := by
  have small0 := terminal 2 (by decide)
  have small1 := prepend 1 (by omega) small0
  have small2 := prepend 2 (by omega) small1
  have small3 := prepend (16*s+17) (by omega) small2
  have small4 := prepend 1 (by omega) small3
  have small5 := prepend 1 (by omega) small4
  have small : cfLen (256*s+286) (128*s+147) = 6 := by
    have h := small5.2.2.2
    ring_nf at h ⊢
    exact h
  have square0 := terminal 2 (by decide)
  have square1 := prepend 1 (by omega) square0
  have square2 := prepend 1 (by omega) square1
  have square3 := prepend 25 (by omega) square2
  have square4 := prepend (s+1) (by omega) square3
  have square5 := prepend 10 (by omega) square4
  have square6 := prepend 1 (by omega) square5
  have square7 := prepend 1 (by omega) square6
  have square8 := prepend 1 (by omega) square7
  have square9 := prepend (4*s+3) (by omega) square8
  have square10 := prepend 1 (by omega) square9
  have square11 := prepend 3 (by omega) square10
  have square : cfLen ((256*s+286)^2) ((128*s+147)^2) = 12 := by
    have h := square11.2.2.2
    set_option maxRecDepth 40000 in
      (ring_nf at h ⊢; exact h)
  have coprime : Nat.gcd (256*s+286) (128*s+147) = 1 := by
    have h := small5.2.2.1
    ring_nf at h ⊢
    exact h
  exact ⟨by omega, by omega, coprime, by rw [small, square]⟩

lemma of_family30 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 30) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have hdiv : n = 256 * (n / 256) + 30 := by
    have := Nat.div_add_mod n 256
    omega
  have hs : 1 ≤ n / 256 := by omega
  have heq : n = 256 * (n / 256 - 1) + 286 := by omega
  rw [heq]
  obtain ⟨hk1, hk2, hg, hcf⟩ := family30 (n / 256 - 1)
  exact ⟨128 * (n / 256 - 1) + 147, hk1, hk2, hg, hcf⟩

theorem main : H1 → H2 → OMA.R_oeis_a336344_R1_H2_R2.H2 := by
  intro h256 h2048 n hn hclass
  obtain ⟨w, hw, hnw⟩ := hclass
  rcases mem_split hw with h30 | hrest | h2048w
  · have : n % 256 = 30 := by
      simpa [h30] using hnw
    exact of_family30 hn this
  · exact h256 n hn ⟨w, hrest, hnw⟩
  · exact h2048 n hn ⟨w, h2048w, hnw⟩

end OMA.R_oeis_a336344_R1_H2_R2_H2_R1
