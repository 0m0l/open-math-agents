import OMAReductions.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 8193 ≤ n ≤ 8342 satisfies the other-residues leftover H3 of OeisA229969.conjecture_3b.R1.H2.R1.H2.R1.
  The leftover is every n > 8342.
-/

namespace OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1_H3_R1

private theorem exists_8193 (hr : ¬ 8193 % 3 = 2) (h1 : ¬ (2*(8193-2)+1).Prime) (h3 : ¬ ((2*(8193-3)+1).Prime ∧ (4*(8193-3)+1).Prime)) (h5 : ¬ ((2*(8193-5)+1).Prime ∧ (12*(8193-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8193 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 56, 8136, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8194 (hr : ¬ 8194 % 3 = 2) (h1 : ¬ (2*(8194-2)+1).Prime) (h3 : ¬ ((2*(8194-3)+1).Prime ∧ (4*(8194-3)+1).Prime)) (h5 : ¬ ((2*(8194-5)+1).Prime ∧ (12*(8194-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8194 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 78, 8115, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8195 (hr : ¬ 8195 % 3 = 2) (h1 : ¬ (2*(8195-2)+1).Prime) (h3 : ¬ ((2*(8195-3)+1).Prime ∧ (4*(8195-3)+1).Prime)) (h5 : ¬ ((2*(8195-5)+1).Prime ∧ (12*(8195-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8195 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8196 (hr : ¬ 8196 % 3 = 2) (h1 : ¬ (2*(8196-2)+1).Prime) (h3 : ¬ ((2*(8196-3)+1).Prime ∧ (4*(8196-3)+1).Prime)) (h5 : ¬ ((2*(8196-5)+1).Prime ∧ (12*(8196-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8196 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 5, 8190, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8197 (hr : ¬ 8197 % 3 = 2) (h1 : ¬ (2*(8197-2)+1).Prime) (h3 : ¬ ((2*(8197-3)+1).Prime ∧ (4*(8197-3)+1).Prime)) (h5 : ¬ ((2*(8197-5)+1).Prime ∧ (12*(8197-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8197 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 30, 8166, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8198 (hr : ¬ 8198 % 3 = 2) (h1 : ¬ (2*(8198-2)+1).Prime) (h3 : ¬ ((2*(8198-3)+1).Prime ∧ (4*(8198-3)+1).Prime)) (h5 : ¬ ((2*(8198-5)+1).Prime ∧ (12*(8198-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8198 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8199 (hr : ¬ 8199 % 3 = 2) (h1 : ¬ (2*(8199-2)+1).Prime) (h3 : ¬ ((2*(8199-3)+1).Prime ∧ (4*(8199-3)+1).Prime)) (h5 : ¬ ((2*(8199-5)+1).Prime ∧ (12*(8199-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8199 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 8, 8190, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8200 (hr : ¬ 8200 % 3 = 2) (h1 : ¬ (2*(8200-2)+1).Prime) (h3 : ¬ ((2*(8200-3)+1).Prime ∧ (4*(8200-3)+1).Prime)) (h5 : ¬ ((2*(8200-5)+1).Prime ∧ (12*(8200-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8200 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 15, 8184, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8201 (hr : ¬ 8201 % 3 = 2) (h1 : ¬ (2*(8201-2)+1).Prime) (h3 : ¬ ((2*(8201-3)+1).Prime ∧ (4*(8201-3)+1).Prime)) (h5 : ¬ ((2*(8201-5)+1).Prime ∧ (12*(8201-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8201 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8202 (hr : ¬ 8202 % 3 = 2) (h1 : ¬ (2*(8202-2)+1).Prime) (h3 : ¬ ((2*(8202-3)+1).Prime ∧ (4*(8202-3)+1).Prime)) (h5 : ¬ ((2*(8202-5)+1).Prime ∧ (12*(8202-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8202 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 11, 8190, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8203 (hr : ¬ 8203 % 3 = 2) (h1 : ¬ (2*(8203-2)+1).Prime) (h3 : ¬ ((2*(8203-3)+1).Prime ∧ (4*(8203-3)+1).Prime)) (h5 : ¬ ((2*(8203-5)+1).Prime ∧ (12*(8203-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8203 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 336, 7866, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8204 (hr : ¬ 8204 % 3 = 2) (h1 : ¬ (2*(8204-2)+1).Prime) (h3 : ¬ ((2*(8204-3)+1).Prime ∧ (4*(8204-3)+1).Prime)) (h5 : ¬ ((2*(8204-5)+1).Prime ∧ (12*(8204-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8204 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8205 (hr : ¬ 8205 % 3 = 2) (h1 : ¬ (2*(8205-2)+1).Prime) (h3 : ¬ ((2*(8205-3)+1).Prime ∧ (4*(8205-3)+1).Prime)) (h5 : ¬ ((2*(8205-5)+1).Prime ∧ (12*(8205-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8205 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 14, 8190, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8206 (hr : ¬ 8206 % 3 = 2) (h1 : ¬ (2*(8206-2)+1).Prime) (h3 : ¬ ((2*(8206-3)+1).Prime ∧ (4*(8206-3)+1).Prime)) (h5 : ¬ ((2*(8206-5)+1).Prime ∧ (12*(8206-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8206 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 36, 8169, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8207 (hr : ¬ 8207 % 3 = 2) (h1 : ¬ (2*(8207-2)+1).Prime) (h3 : ¬ ((2*(8207-3)+1).Prime ∧ (4*(8207-3)+1).Prime)) (h5 : ¬ ((2*(8207-5)+1).Prime ∧ (12*(8207-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8207 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8208 (hr : ¬ 8208 % 3 = 2) (h1 : ¬ (2*(8208-2)+1).Prime) (h3 : ¬ ((2*(8208-3)+1).Prime ∧ (4*(8208-3)+1).Prime)) (h5 : ¬ ((2*(8208-5)+1).Prime ∧ (12*(8208-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8208 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 96, 8111, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8209 (hr : ¬ 8209 % 3 = 2) (h1 : ¬ (2*(8209-2)+1).Prime) (h3 : ¬ ((2*(8209-3)+1).Prime ∧ (4*(8209-3)+1).Prime)) (h5 : ¬ ((2*(8209-5)+1).Prime ∧ (12*(8209-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8209 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 75, 8133, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8210 (hr : ¬ 8210 % 3 = 2) (h1 : ¬ (2*(8210-2)+1).Prime) (h3 : ¬ ((2*(8210-3)+1).Prime ∧ (4*(8210-3)+1).Prime)) (h5 : ¬ ((2*(8210-5)+1).Prime ∧ (12*(8210-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8210 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8211 (hr : ¬ 8211 % 3 = 2) (h1 : ¬ (2*(8211-2)+1).Prime) (h3 : ¬ ((2*(8211-3)+1).Prime ∧ (4*(8211-3)+1).Prime)) (h5 : ¬ ((2*(8211-5)+1).Prime ∧ (12*(8211-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8211 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd ⟨by norm_num, by norm_num⟩ h3
private theorem exists_8212 (hr : ¬ 8212 % 3 = 2) (h1 : ¬ (2*(8212-2)+1).Prime) (h3 : ¬ ((2*(8212-3)+1).Prime ∧ (4*(8212-3)+1).Prime)) (h5 : ¬ ((2*(8212-5)+1).Prime ∧ (12*(8212-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8212 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8213 (hr : ¬ 8213 % 3 = 2) (h1 : ¬ (2*(8213-2)+1).Prime) (h3 : ¬ ((2*(8213-3)+1).Prime ∧ (4*(8213-3)+1).Prime)) (h5 : ¬ ((2*(8213-5)+1).Prime ∧ (12*(8213-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8213 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8214 (hr : ¬ 8214 % 3 = 2) (h1 : ¬ (2*(8214-2)+1).Prime) (h3 : ¬ ((2*(8214-3)+1).Prime ∧ (4*(8214-3)+1).Prime)) (h5 : ¬ ((2*(8214-5)+1).Prime ∧ (12*(8214-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8214 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 3, 8210, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8215 (hr : ¬ 8215 % 3 = 2) (h1 : ¬ (2*(8215-2)+1).Prime) (h3 : ¬ ((2*(8215-3)+1).Prime ∧ (4*(8215-3)+1).Prime)) (h5 : ¬ ((2*(8215-5)+1).Prime ∧ (12*(8215-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8215 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8216 (hr : ¬ 8216 % 3 = 2) (h1 : ¬ (2*(8216-2)+1).Prime) (h3 : ¬ ((2*(8216-3)+1).Prime ∧ (4*(8216-3)+1).Prime)) (h5 : ¬ ((2*(8216-5)+1).Prime ∧ (12*(8216-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8216 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8217 (hr : ¬ 8217 % 3 = 2) (h1 : ¬ (2*(8217-2)+1).Prime) (h3 : ¬ ((2*(8217-3)+1).Prime ∧ (4*(8217-3)+1).Prime)) (h5 : ¬ ((2*(8217-5)+1).Prime ∧ (12*(8217-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8217 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 3, 8213, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8218 (hr : ¬ 8218 % 3 = 2) (h1 : ¬ (2*(8218-2)+1).Prime) (h3 : ¬ ((2*(8218-3)+1).Prime ∧ (4*(8218-3)+1).Prime)) (h5 : ¬ ((2*(8218-5)+1).Prime ∧ (12*(8218-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8218 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8219 (hr : ¬ 8219 % 3 = 2) (h1 : ¬ (2*(8219-2)+1).Prime) (h3 : ¬ ((2*(8219-3)+1).Prime ∧ (4*(8219-3)+1).Prime)) (h5 : ¬ ((2*(8219-5)+1).Prime ∧ (12*(8219-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8219 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8220 (hr : ¬ 8220 % 3 = 2) (h1 : ¬ (2*(8220-2)+1).Prime) (h3 : ¬ ((2*(8220-3)+1).Prime ∧ (4*(8220-3)+1).Prime)) (h5 : ¬ ((2*(8220-5)+1).Prime ∧ (12*(8220-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8220 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 3, 8216, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8221 (hr : ¬ 8221 % 3 = 2) (h1 : ¬ (2*(8221-2)+1).Prime) (h3 : ¬ ((2*(8221-3)+1).Prime ∧ (4*(8221-3)+1).Prime)) (h5 : ¬ ((2*(8221-5)+1).Prime ∧ (12*(8221-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8221 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 15, 8205, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8222 (hr : ¬ 8222 % 3 = 2) (h1 : ¬ (2*(8222-2)+1).Prime) (h3 : ¬ ((2*(8222-3)+1).Prime ∧ (4*(8222-3)+1).Prime)) (h5 : ¬ ((2*(8222-5)+1).Prime ∧ (12*(8222-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8222 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8223 (hr : ¬ 8223 % 3 = 2) (h1 : ¬ (2*(8223-2)+1).Prime) (h3 : ¬ ((2*(8223-3)+1).Prime ∧ (4*(8223-3)+1).Prime)) (h5 : ¬ ((2*(8223-5)+1).Prime ∧ (12*(8223-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8223 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 86, 8136, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8224 (hr : ¬ 8224 % 3 = 2) (h1 : ¬ (2*(8224-2)+1).Prime) (h3 : ¬ ((2*(8224-3)+1).Prime ∧ (4*(8224-3)+1).Prime)) (h5 : ¬ ((2*(8224-5)+1).Prime ∧ (12*(8224-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8224 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 15, 8208, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8225 (hr : ¬ 8225 % 3 = 2) (h1 : ¬ (2*(8225-2)+1).Prime) (h3 : ¬ ((2*(8225-3)+1).Prime ∧ (4*(8225-3)+1).Prime)) (h5 : ¬ ((2*(8225-5)+1).Prime ∧ (12*(8225-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8225 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8226 (hr : ¬ 8226 % 3 = 2) (h1 : ¬ (2*(8226-2)+1).Prime) (h3 : ¬ ((2*(8226-3)+1).Prime ∧ (4*(8226-3)+1).Prime)) (h5 : ¬ ((2*(8226-5)+1).Prime ∧ (12*(8226-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8226 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 111, 8114, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8227 (hr : ¬ 8227 % 3 = 2) (h1 : ¬ (2*(8227-2)+1).Prime) (h3 : ¬ ((2*(8227-3)+1).Prime ∧ (4*(8227-3)+1).Prime)) (h5 : ¬ ((2*(8227-5)+1).Prime ∧ (12*(8227-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8227 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8228 (hr : ¬ 8228 % 3 = 2) (h1 : ¬ (2*(8228-2)+1).Prime) (h3 : ¬ ((2*(8228-3)+1).Prime ∧ (4*(8228-3)+1).Prime)) (h5 : ¬ ((2*(8228-5)+1).Prime ∧ (12*(8228-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8228 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8229 (hr : ¬ 8229 % 3 = 2) (h1 : ¬ (2*(8229-2)+1).Prime) (h3 : ¬ ((2*(8229-3)+1).Prime ∧ (4*(8229-3)+1).Prime)) (h5 : ¬ ((2*(8229-5)+1).Prime ∧ (12*(8229-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8229 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 5, 8223, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8230 (hr : ¬ 8230 % 3 = 2) (h1 : ¬ (2*(8230-2)+1).Prime) (h3 : ¬ ((2*(8230-3)+1).Prime ∧ (4*(8230-3)+1).Prime)) (h5 : ¬ ((2*(8230-5)+1).Prime ∧ (12*(8230-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8230 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 48, 8181, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8231 (hr : ¬ 8231 % 3 = 2) (h1 : ¬ (2*(8231-2)+1).Prime) (h3 : ¬ ((2*(8231-3)+1).Prime ∧ (4*(8231-3)+1).Prime)) (h5 : ¬ ((2*(8231-5)+1).Prime ∧ (12*(8231-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8231 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8232 (hr : ¬ 8232 % 3 = 2) (h1 : ¬ (2*(8232-2)+1).Prime) (h3 : ¬ ((2*(8232-3)+1).Prime ∧ (4*(8232-3)+1).Prime)) (h5 : ¬ ((2*(8232-5)+1).Prime ∧ (12*(8232-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8232 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 5, 8226, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8233 (hr : ¬ 8233 % 3 = 2) (h1 : ¬ (2*(8233-2)+1).Prime) (h3 : ¬ ((2*(8233-3)+1).Prime ∧ (4*(8233-3)+1).Prime)) (h5 : ¬ ((2*(8233-5)+1).Prime ∧ (12*(8233-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8233 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 6, 8226, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8234 (hr : ¬ 8234 % 3 = 2) (h1 : ¬ (2*(8234-2)+1).Prime) (h3 : ¬ ((2*(8234-3)+1).Prime ∧ (4*(8234-3)+1).Prime)) (h5 : ¬ ((2*(8234-5)+1).Prime ∧ (12*(8234-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8234 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8235 (hr : ¬ 8235 % 3 = 2) (h1 : ¬ (2*(8235-2)+1).Prime) (h3 : ¬ ((2*(8235-3)+1).Prime ∧ (4*(8235-3)+1).Prime)) (h5 : ¬ ((2*(8235-5)+1).Prime ∧ (12*(8235-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8235 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 8, 8226, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8236 (hr : ¬ 8236 % 3 = 2) (h1 : ¬ (2*(8236-2)+1).Prime) (h3 : ¬ ((2*(8236-3)+1).Prime ∧ (4*(8236-3)+1).Prime)) (h5 : ¬ ((2*(8236-5)+1).Prime ∧ (12*(8236-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8236 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 54, 8181, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8237 (hr : ¬ 8237 % 3 = 2) (h1 : ¬ (2*(8237-2)+1).Prime) (h3 : ¬ ((2*(8237-3)+1).Prime ∧ (4*(8237-3)+1).Prime)) (h5 : ¬ ((2*(8237-5)+1).Prime ∧ (12*(8237-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8237 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8238 (hr : ¬ 8238 % 3 = 2) (h1 : ¬ (2*(8238-2)+1).Prime) (h3 : ¬ ((2*(8238-3)+1).Prime ∧ (4*(8238-3)+1).Prime)) (h5 : ¬ ((2*(8238-5)+1).Prime ∧ (12*(8238-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8238 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 56, 8181, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8239 (hr : ¬ 8239 % 3 = 2) (h1 : ¬ (2*(8239-2)+1).Prime) (h3 : ¬ ((2*(8239-3)+1).Prime ∧ (4*(8239-3)+1).Prime)) (h5 : ¬ ((2*(8239-5)+1).Prime ∧ (12*(8239-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8239 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 33, 8205, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8240 (hr : ¬ 8240 % 3 = 2) (h1 : ¬ (2*(8240-2)+1).Prime) (h3 : ¬ ((2*(8240-3)+1).Prime ∧ (4*(8240-3)+1).Prime)) (h5 : ¬ ((2*(8240-5)+1).Prime ∧ (12*(8240-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8240 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8241 (hr : ¬ 8241 % 3 = 2) (h1 : ¬ (2*(8241-2)+1).Prime) (h3 : ¬ ((2*(8241-3)+1).Prime ∧ (4*(8241-3)+1).Prime)) (h5 : ¬ ((2*(8241-5)+1).Prime ∧ (12*(8241-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8241 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 30, 8210, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8242 (hr : ¬ 8242 % 3 = 2) (h1 : ¬ (2*(8242-2)+1).Prime) (h3 : ¬ ((2*(8242-3)+1).Prime ∧ (4*(8242-3)+1).Prime)) (h5 : ¬ ((2*(8242-5)+1).Prime ∧ (12*(8242-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8242 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8243 (hr : ¬ 8243 % 3 = 2) (h1 : ¬ (2*(8243-2)+1).Prime) (h3 : ¬ ((2*(8243-3)+1).Prime ∧ (4*(8243-3)+1).Prime)) (h5 : ¬ ((2*(8243-5)+1).Prime ∧ (12*(8243-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8243 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8244 (hr : ¬ 8244 % 3 = 2) (h1 : ¬ (2*(8244-2)+1).Prime) (h3 : ¬ ((2*(8244-3)+1).Prime ∧ (4*(8244-3)+1).Prime)) (h5 : ¬ ((2*(8244-5)+1).Prime ∧ (12*(8244-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8244 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 20, 8223, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8245 (hr : ¬ 8245 % 3 = 2) (h1 : ¬ (2*(8245-2)+1).Prime) (h3 : ¬ ((2*(8245-3)+1).Prime ∧ (4*(8245-3)+1).Prime)) (h5 : ¬ ((2*(8245-5)+1).Prime ∧ (12*(8245-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8245 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8246 (hr : ¬ 8246 % 3 = 2) (h1 : ¬ (2*(8246-2)+1).Prime) (h3 : ¬ ((2*(8246-3)+1).Prime ∧ (4*(8246-3)+1).Prime)) (h5 : ¬ ((2*(8246-5)+1).Prime ∧ (12*(8246-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8246 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8247 (hr : ¬ 8247 % 3 = 2) (h1 : ¬ (2*(8247-2)+1).Prime) (h3 : ¬ ((2*(8247-3)+1).Prime ∧ (4*(8247-3)+1).Prime)) (h5 : ¬ ((2*(8247-5)+1).Prime ∧ (12*(8247-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8247 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 3, 8243, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8248 (hr : ¬ 8248 % 3 = 2) (h1 : ¬ (2*(8248-2)+1).Prime) (h3 : ¬ ((2*(8248-3)+1).Prime ∧ (4*(8248-3)+1).Prime)) (h5 : ¬ ((2*(8248-5)+1).Prime ∧ (12*(8248-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8248 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8249 (hr : ¬ 8249 % 3 = 2) (h1 : ¬ (2*(8249-2)+1).Prime) (h3 : ¬ ((2*(8249-3)+1).Prime ∧ (4*(8249-3)+1).Prime)) (h5 : ¬ ((2*(8249-5)+1).Prime ∧ (12*(8249-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8249 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8250 (hr : ¬ 8250 % 3 = 2) (h1 : ¬ (2*(8250-2)+1).Prime) (h3 : ¬ ((2*(8250-3)+1).Prime ∧ (4*(8250-3)+1).Prime)) (h5 : ¬ ((2*(8250-5)+1).Prime ∧ (12*(8250-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8250 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 3, 8246, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8251 (hr : ¬ 8251 % 3 = 2) (h1 : ¬ (2*(8251-2)+1).Prime) (h3 : ¬ ((2*(8251-3)+1).Prime ∧ (4*(8251-3)+1).Prime)) (h5 : ¬ ((2*(8251-5)+1).Prime ∧ (12*(8251-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8251 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd ⟨by norm_num, by norm_num⟩ h5
private theorem exists_8252 (hr : ¬ 8252 % 3 = 2) (h1 : ¬ (2*(8252-2)+1).Prime) (h3 : ¬ ((2*(8252-3)+1).Prime ∧ (4*(8252-3)+1).Prime)) (h5 : ¬ ((2*(8252-5)+1).Prime ∧ (12*(8252-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8252 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8253 (hr : ¬ 8253 % 3 = 2) (h1 : ¬ (2*(8253-2)+1).Prime) (h3 : ¬ ((2*(8253-3)+1).Prime ∧ (4*(8253-3)+1).Prime)) (h5 : ¬ ((2*(8253-5)+1).Prime ∧ (12*(8253-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8253 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 6, 8246, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8254 (hr : ¬ 8254 % 3 = 2) (h1 : ¬ (2*(8254-2)+1).Prime) (h3 : ¬ ((2*(8254-3)+1).Prime ∧ (4*(8254-3)+1).Prime)) (h5 : ¬ ((2*(8254-5)+1).Prime ∧ (12*(8254-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8254 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 15, 8238, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8255 (hr : ¬ 8255 % 3 = 2) (h1 : ¬ (2*(8255-2)+1).Prime) (h3 : ¬ ((2*(8255-3)+1).Prime ∧ (4*(8255-3)+1).Prime)) (h5 : ¬ ((2*(8255-5)+1).Prime ∧ (12*(8255-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8255 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8256 (hr : ¬ 8256 % 3 = 2) (h1 : ¬ (2*(8256-2)+1).Prime) (h3 : ¬ ((2*(8256-3)+1).Prime ∧ (4*(8256-3)+1).Prime)) (h5 : ¬ ((2*(8256-5)+1).Prime ∧ (12*(8256-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8256 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 9, 8246, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8257 (hr : ¬ 8257 % 3 = 2) (h1 : ¬ (2*(8257-2)+1).Prime) (h3 : ¬ ((2*(8257-3)+1).Prime ∧ (4*(8257-3)+1).Prime)) (h5 : ¬ ((2*(8257-5)+1).Prime ∧ (12*(8257-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8257 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 33, 8223, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8258 (hr : ¬ 8258 % 3 = 2) (h1 : ¬ (2*(8258-2)+1).Prime) (h3 : ¬ ((2*(8258-3)+1).Prime ∧ (4*(8258-3)+1).Prime)) (h5 : ¬ ((2*(8258-5)+1).Prime ∧ (12*(8258-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8258 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8259 (hr : ¬ 8259 % 3 = 2) (h1 : ¬ (2*(8259-2)+1).Prime) (h3 : ¬ ((2*(8259-3)+1).Prime ∧ (4*(8259-3)+1).Prime)) (h5 : ¬ ((2*(8259-5)+1).Prime ∧ (12*(8259-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8259 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 35, 8223, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8260 (hr : ¬ 8260 % 3 = 2) (h1 : ¬ (2*(8260-2)+1).Prime) (h3 : ¬ ((2*(8260-3)+1).Prime ∧ (4*(8260-3)+1).Prime)) (h5 : ¬ ((2*(8260-5)+1).Prime ∧ (12*(8260-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8260 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 21, 8238, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8261 (hr : ¬ 8261 % 3 = 2) (h1 : ¬ (2*(8261-2)+1).Prime) (h3 : ¬ ((2*(8261-3)+1).Prime ∧ (4*(8261-3)+1).Prime)) (h5 : ¬ ((2*(8261-5)+1).Prime ∧ (12*(8261-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8261 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8262 (hr : ¬ 8262 % 3 = 2) (h1 : ¬ (2*(8262-2)+1).Prime) (h3 : ¬ ((2*(8262-3)+1).Prime ∧ (4*(8262-3)+1).Prime)) (h5 : ¬ ((2*(8262-5)+1).Prime ∧ (12*(8262-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8262 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd ⟨by norm_num, by norm_num⟩ h3
private theorem exists_8263 (hr : ¬ 8263 % 3 = 2) (h1 : ¬ (2*(8263-2)+1).Prime) (h3 : ¬ ((2*(8263-3)+1).Prime ∧ (4*(8263-3)+1).Prime)) (h5 : ¬ ((2*(8263-5)+1).Prime ∧ (12*(8263-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8263 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 576, 7686, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8264 (hr : ¬ 8264 % 3 = 2) (h1 : ¬ (2*(8264-2)+1).Prime) (h3 : ¬ ((2*(8264-3)+1).Prime ∧ (4*(8264-3)+1).Prime)) (h5 : ¬ ((2*(8264-5)+1).Prime ∧ (12*(8264-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8264 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8265 (hr : ¬ 8265 % 3 = 2) (h1 : ¬ (2*(8265-2)+1).Prime) (h3 : ¬ ((2*(8265-3)+1).Prime ∧ (4*(8265-3)+1).Prime)) (h5 : ¬ ((2*(8265-5)+1).Prime ∧ (12*(8265-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8265 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 5, 8259, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8266 (hr : ¬ 8266 % 3 = 2) (h1 : ¬ (2*(8266-2)+1).Prime) (h3 : ¬ ((2*(8266-3)+1).Prime ∧ (4*(8266-3)+1).Prime)) (h5 : ¬ ((2*(8266-5)+1).Prime ∧ (12*(8266-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8266 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8267 (hr : ¬ 8267 % 3 = 2) (h1 : ¬ (2*(8267-2)+1).Prime) (h3 : ¬ ((2*(8267-3)+1).Prime ∧ (4*(8267-3)+1).Prime)) (h5 : ¬ ((2*(8267-5)+1).Prime ∧ (12*(8267-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8267 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8268 (hr : ¬ 8268 % 3 = 2) (h1 : ¬ (2*(8268-2)+1).Prime) (h3 : ¬ ((2*(8268-3)+1).Prime ∧ (4*(8268-3)+1).Prime)) (h5 : ¬ ((2*(8268-5)+1).Prime ∧ (12*(8268-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8268 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 41, 8226, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8269 (hr : ¬ 8269 % 3 = 2) (h1 : ¬ (2*(8269-2)+1).Prime) (h3 : ¬ ((2*(8269-3)+1).Prime ∧ (4*(8269-3)+1).Prime)) (h5 : ¬ ((2*(8269-5)+1).Prime ∧ (12*(8269-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8269 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 9, 8259, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8270 (hr : ¬ 8270 % 3 = 2) (h1 : ¬ (2*(8270-2)+1).Prime) (h3 : ¬ ((2*(8270-3)+1).Prime ∧ (4*(8270-3)+1).Prime)) (h5 : ¬ ((2*(8270-5)+1).Prime ∧ (12*(8270-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8270 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8271 (hr : ¬ 8271 % 3 = 2) (h1 : ¬ (2*(8271-2)+1).Prime) (h3 : ¬ ((2*(8271-3)+1).Prime ∧ (4*(8271-3)+1).Prime)) (h5 : ¬ ((2*(8271-5)+1).Prime ∧ (12*(8271-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8271 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 65, 8205, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8272 (hr : ¬ 8272 % 3 = 2) (h1 : ¬ (2*(8272-2)+1).Prime) (h3 : ¬ ((2*(8272-3)+1).Prime ∧ (4*(8272-3)+1).Prime)) (h5 : ¬ ((2*(8272-5)+1).Prime ∧ (12*(8272-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8272 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 81, 8190, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8273 (hr : ¬ 8273 % 3 = 2) (h1 : ¬ (2*(8273-2)+1).Prime) (h3 : ¬ ((2*(8273-3)+1).Prime ∧ (4*(8273-3)+1).Prime)) (h5 : ¬ ((2*(8273-5)+1).Prime ∧ (12*(8273-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8273 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8274 (hr : ¬ 8274 % 3 = 2) (h1 : ¬ (2*(8274-2)+1).Prime) (h3 : ¬ ((2*(8274-3)+1).Prime ∧ (4*(8274-3)+1).Prime)) (h5 : ¬ ((2*(8274-5)+1).Prime ∧ (12*(8274-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8274 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 33, 8240, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8275 (hr : ¬ 8275 % 3 = 2) (h1 : ¬ (2*(8275-2)+1).Prime) (h3 : ¬ ((2*(8275-3)+1).Prime ∧ (4*(8275-3)+1).Prime)) (h5 : ¬ ((2*(8275-5)+1).Prime ∧ (12*(8275-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8275 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8276 (hr : ¬ 8276 % 3 = 2) (h1 : ¬ (2*(8276-2)+1).Prime) (h3 : ¬ ((2*(8276-3)+1).Prime ∧ (4*(8276-3)+1).Prime)) (h5 : ¬ ((2*(8276-5)+1).Prime ∧ (12*(8276-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8276 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8277 (hr : ¬ 8277 % 3 = 2) (h1 : ¬ (2*(8277-2)+1).Prime) (h3 : ¬ ((2*(8277-3)+1).Prime ∧ (4*(8277-3)+1).Prime)) (h5 : ¬ ((2*(8277-5)+1).Prime ∧ (12*(8277-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8277 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 3, 8273, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8278 (hr : ¬ 8278 % 3 = 2) (h1 : ¬ (2*(8278-2)+1).Prime) (h3 : ¬ ((2*(8278-3)+1).Prime ∧ (4*(8278-3)+1).Prime)) (h5 : ¬ ((2*(8278-5)+1).Prime ∧ (12*(8278-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8278 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8279 (hr : ¬ 8279 % 3 = 2) (h1 : ¬ (2*(8279-2)+1).Prime) (h3 : ¬ ((2*(8279-3)+1).Prime ∧ (4*(8279-3)+1).Prime)) (h5 : ¬ ((2*(8279-5)+1).Prime ∧ (12*(8279-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8279 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8280 (hr : ¬ 8280 % 3 = 2) (h1 : ¬ (2*(8280-2)+1).Prime) (h3 : ¬ ((2*(8280-3)+1).Prime ∧ (4*(8280-3)+1).Prime)) (h5 : ¬ ((2*(8280-5)+1).Prime ∧ (12*(8280-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8280 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 6, 8273, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8281 (hr : ¬ 8281 % 3 = 2) (h1 : ¬ (2*(8281-2)+1).Prime) (h3 : ¬ ((2*(8281-3)+1).Prime ∧ (4*(8281-3)+1).Prime)) (h5 : ¬ ((2*(8281-5)+1).Prime ∧ (12*(8281-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8281 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 54, 8226, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8282 (hr : ¬ 8282 % 3 = 2) (h1 : ¬ (2*(8282-2)+1).Prime) (h3 : ¬ ((2*(8282-3)+1).Prime ∧ (4*(8282-3)+1).Prime)) (h5 : ¬ ((2*(8282-5)+1).Prime ∧ (12*(8282-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8282 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8283 (hr : ¬ 8283 % 3 = 2) (h1 : ¬ (2*(8283-2)+1).Prime) (h3 : ¬ ((2*(8283-3)+1).Prime ∧ (4*(8283-3)+1).Prime)) (h5 : ¬ ((2*(8283-5)+1).Prime ∧ (12*(8283-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8283 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 146, 8136, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8284 (hr : ¬ 8284 % 3 = 2) (h1 : ¬ (2*(8284-2)+1).Prime) (h3 : ¬ ((2*(8284-3)+1).Prime ∧ (4*(8284-3)+1).Prime)) (h5 : ¬ ((2*(8284-5)+1).Prime ∧ (12*(8284-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8284 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 3, 8280, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8285 (hr : ¬ 8285 % 3 = 2) (h1 : ¬ (2*(8285-2)+1).Prime) (h3 : ¬ ((2*(8285-3)+1).Prime ∧ (4*(8285-3)+1).Prime)) (h5 : ¬ ((2*(8285-5)+1).Prime ∧ (12*(8285-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8285 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8286 (hr : ¬ 8286 % 3 = 2) (h1 : ¬ (2*(8286-2)+1).Prime) (h3 : ¬ ((2*(8286-3)+1).Prime ∧ (4*(8286-3)+1).Prime)) (h5 : ¬ ((2*(8286-5)+1).Prime ∧ (12*(8286-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8286 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 26, 8259, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8287 (hr : ¬ 8287 % 3 = 2) (h1 : ¬ (2*(8287-2)+1).Prime) (h3 : ¬ ((2*(8287-3)+1).Prime ∧ (4*(8287-3)+1).Prime)) (h5 : ¬ ((2*(8287-5)+1).Prime ∧ (12*(8287-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8287 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 105, 8181, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8288 (hr : ¬ 8288 % 3 = 2) (h1 : ¬ (2*(8288-2)+1).Prime) (h3 : ¬ ((2*(8288-3)+1).Prime ∧ (4*(8288-3)+1).Prime)) (h5 : ¬ ((2*(8288-5)+1).Prime ∧ (12*(8288-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8288 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8289 (hr : ¬ 8289 % 3 = 2) (h1 : ¬ (2*(8289-2)+1).Prime) (h3 : ¬ ((2*(8289-3)+1).Prime ∧ (4*(8289-3)+1).Prime)) (h5 : ¬ ((2*(8289-5)+1).Prime ∧ (12*(8289-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8289 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 29, 8259, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8290 (hr : ¬ 8290 % 3 = 2) (h1 : ¬ (2*(8290-2)+1).Prime) (h3 : ¬ ((2*(8290-3)+1).Prime ∧ (4*(8290-3)+1).Prime)) (h5 : ¬ ((2*(8290-5)+1).Prime ∧ (12*(8290-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8290 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 6, 8283, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8291 (hr : ¬ 8291 % 3 = 2) (h1 : ¬ (2*(8291-2)+1).Prime) (h3 : ¬ ((2*(8291-3)+1).Prime ∧ (4*(8291-3)+1).Prime)) (h5 : ¬ ((2*(8291-5)+1).Prime ∧ (12*(8291-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8291 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8292 (hr : ¬ 8292 % 3 = 2) (h1 : ¬ (2*(8292-2)+1).Prime) (h3 : ¬ ((2*(8292-3)+1).Prime ∧ (4*(8292-3)+1).Prime)) (h5 : ¬ ((2*(8292-5)+1).Prime ∧ (12*(8292-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8292 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 8, 8283, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8293 (hr : ¬ 8293 % 3 = 2) (h1 : ¬ (2*(8293-2)+1).Prime) (h3 : ¬ ((2*(8293-3)+1).Prime ∧ (4*(8293-3)+1).Prime)) (h5 : ¬ ((2*(8293-5)+1).Prime ∧ (12*(8293-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8293 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 606, 7686, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8294 (hr : ¬ 8294 % 3 = 2) (h1 : ¬ (2*(8294-2)+1).Prime) (h3 : ¬ ((2*(8294-3)+1).Prime ∧ (4*(8294-3)+1).Prime)) (h5 : ¬ ((2*(8294-5)+1).Prime ∧ (12*(8294-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8294 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8295 (hr : ¬ 8295 % 3 = 2) (h1 : ¬ (2*(8295-2)+1).Prime) (h3 : ¬ ((2*(8295-3)+1).Prime ∧ (4*(8295-3)+1).Prime)) (h5 : ¬ ((2*(8295-5)+1).Prime ∧ (12*(8295-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8295 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 14, 8280, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8296 (hr : ¬ 8296 % 3 = 2) (h1 : ¬ (2*(8296-2)+1).Prime) (h3 : ¬ ((2*(8296-3)+1).Prime ∧ (4*(8296-3)+1).Prime)) (h5 : ¬ ((2*(8296-5)+1).Prime ∧ (12*(8296-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8296 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 15, 8280, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8297 (hr : ¬ 8297 % 3 = 2) (h1 : ¬ (2*(8297-2)+1).Prime) (h3 : ¬ ((2*(8297-3)+1).Prime ∧ (4*(8297-3)+1).Prime)) (h5 : ¬ ((2*(8297-5)+1).Prime ∧ (12*(8297-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8297 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8298 (hr : ¬ 8298 % 3 = 2) (h1 : ¬ (2*(8298-2)+1).Prime) (h3 : ¬ ((2*(8298-3)+1).Prime ∧ (4*(8298-3)+1).Prime)) (h5 : ¬ ((2*(8298-5)+1).Prime ∧ (12*(8298-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8298 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 131, 8166, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8299 (hr : ¬ 8299 % 3 = 2) (h1 : ¬ (2*(8299-2)+1).Prime) (h3 : ¬ ((2*(8299-3)+1).Prime ∧ (4*(8299-3)+1).Prime)) (h5 : ¬ ((2*(8299-5)+1).Prime ∧ (12*(8299-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8299 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 183, 8115, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8300 (hr : ¬ 8300 % 3 = 2) (h1 : ¬ (2*(8300-2)+1).Prime) (h3 : ¬ ((2*(8300-3)+1).Prime ∧ (4*(8300-3)+1).Prime)) (h5 : ¬ ((2*(8300-5)+1).Prime ∧ (12*(8300-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8300 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8301 (hr : ¬ 8301 % 3 = 2) (h1 : ¬ (2*(8301-2)+1).Prime) (h3 : ¬ ((2*(8301-3)+1).Prime ∧ (4*(8301-3)+1).Prime)) (h5 : ¬ ((2*(8301-5)+1).Prime ∧ (12*(8301-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8301 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 41, 8259, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8302 (hr : ¬ 8302 % 3 = 2) (h1 : ¬ (2*(8302-2)+1).Prime) (h3 : ¬ ((2*(8302-3)+1).Prime ∧ (4*(8302-3)+1).Prime)) (h5 : ¬ ((2*(8302-5)+1).Prime ∧ (12*(8302-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8302 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 135, 8166, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8303 (hr : ¬ 8303 % 3 = 2) (h1 : ¬ (2*(8303-2)+1).Prime) (h3 : ¬ ((2*(8303-3)+1).Prime ∧ (4*(8303-3)+1).Prime)) (h5 : ¬ ((2*(8303-5)+1).Prime ∧ (12*(8303-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8303 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8304 (hr : ¬ 8304 % 3 = 2) (h1 : ¬ (2*(8304-2)+1).Prime) (h3 : ¬ ((2*(8304-3)+1).Prime ∧ (4*(8304-3)+1).Prime)) (h5 : ¬ ((2*(8304-5)+1).Prime ∧ (12*(8304-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8304 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 23, 8280, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8305 (hr : ¬ 8305 % 3 = 2) (h1 : ¬ (2*(8305-2)+1).Prime) (h3 : ¬ ((2*(8305-3)+1).Prime ∧ (4*(8305-3)+1).Prime)) (h5 : ¬ ((2*(8305-5)+1).Prime ∧ (12*(8305-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8305 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8306 (hr : ¬ 8306 % 3 = 2) (h1 : ¬ (2*(8306-2)+1).Prime) (h3 : ¬ ((2*(8306-3)+1).Prime ∧ (4*(8306-3)+1).Prime)) (h5 : ¬ ((2*(8306-5)+1).Prime ∧ (12*(8306-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8306 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8307 (hr : ¬ 8307 % 3 = 2) (h1 : ¬ (2*(8307-2)+1).Prime) (h3 : ¬ ((2*(8307-3)+1).Prime ∧ (4*(8307-3)+1).Prime)) (h5 : ¬ ((2*(8307-5)+1).Prime ∧ (12*(8307-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8307 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 23, 8283, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8308 (hr : ¬ 8308 % 3 = 2) (h1 : ¬ (2*(8308-2)+1).Prime) (h3 : ¬ ((2*(8308-3)+1).Prime ∧ (4*(8308-3)+1).Prime)) (h5 : ¬ ((2*(8308-5)+1).Prime ∧ (12*(8308-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8308 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 441, 7866, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8309 (hr : ¬ 8309 % 3 = 2) (h1 : ¬ (2*(8309-2)+1).Prime) (h3 : ¬ ((2*(8309-3)+1).Prime ∧ (4*(8309-3)+1).Prime)) (h5 : ¬ ((2*(8309-5)+1).Prime ∧ (12*(8309-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8309 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8310 (hr : ¬ 8310 % 3 = 2) (h1 : ¬ (2*(8310-2)+1).Prime) (h3 : ¬ ((2*(8310-3)+1).Prime ∧ (4*(8310-3)+1).Prime)) (h5 : ¬ ((2*(8310-5)+1).Prime ∧ (12*(8310-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8310 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 8, 8301, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8311 (hr : ¬ 8311 % 3 = 2) (h1 : ¬ (2*(8311-2)+1).Prime) (h3 : ¬ ((2*(8311-3)+1).Prime ∧ (4*(8311-3)+1).Prime)) (h5 : ¬ ((2*(8311-5)+1).Prime ∧ (12*(8311-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8311 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8312 (hr : ¬ 8312 % 3 = 2) (h1 : ¬ (2*(8312-2)+1).Prime) (h3 : ¬ ((2*(8312-3)+1).Prime ∧ (4*(8312-3)+1).Prime)) (h5 : ¬ ((2*(8312-5)+1).Prime ∧ (12*(8312-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8312 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8313 (hr : ¬ 8313 % 3 = 2) (h1 : ¬ (2*(8313-2)+1).Prime) (h3 : ¬ ((2*(8313-3)+1).Prime ∧ (4*(8313-3)+1).Prime)) (h5 : ¬ ((2*(8313-5)+1).Prime ∧ (12*(8313-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8313 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 26, 8286, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8314 (hr : ¬ 8314 % 3 = 2) (h1 : ¬ (2*(8314-2)+1).Prime) (h3 : ¬ ((2*(8314-3)+1).Prime ∧ (4*(8314-3)+1).Prime)) (h5 : ¬ ((2*(8314-5)+1).Prime ∧ (12*(8314-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8314 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd ⟨by norm_num, by norm_num⟩ h5
private theorem exists_8315 (hr : ¬ 8315 % 3 = 2) (h1 : ¬ (2*(8315-2)+1).Prime) (h3 : ¬ ((2*(8315-3)+1).Prime ∧ (4*(8315-3)+1).Prime)) (h5 : ¬ ((2*(8315-5)+1).Prime ∧ (12*(8315-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8315 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8316 (hr : ¬ 8316 % 3 = 2) (h1 : ¬ (2*(8316-2)+1).Prime) (h3 : ¬ ((2*(8316-3)+1).Prime ∧ (4*(8316-3)+1).Prime)) (h5 : ¬ ((2*(8316-5)+1).Prime ∧ (12*(8316-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8316 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 6, 8309, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8317 (hr : ¬ 8317 % 3 = 2) (h1 : ¬ (2*(8317-2)+1).Prime) (h3 : ¬ ((2*(8317-3)+1).Prime ∧ (4*(8317-3)+1).Prime)) (h5 : ¬ ((2*(8317-5)+1).Prime ∧ (12*(8317-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8317 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8318 (hr : ¬ 8318 % 3 = 2) (h1 : ¬ (2*(8318-2)+1).Prime) (h3 : ¬ ((2*(8318-3)+1).Prime ∧ (4*(8318-3)+1).Prime)) (h5 : ¬ ((2*(8318-5)+1).Prime ∧ (12*(8318-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8318 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8319 (hr : ¬ 8319 % 3 = 2) (h1 : ¬ (2*(8319-2)+1).Prime) (h3 : ¬ ((2*(8319-3)+1).Prime ∧ (4*(8319-3)+1).Prime)) (h5 : ¬ ((2*(8319-5)+1).Prime ∧ (12*(8319-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8319 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 3, 8315, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8320 (hr : ¬ 8320 % 3 = 2) (h1 : ¬ (2*(8320-2)+1).Prime) (h3 : ¬ ((2*(8320-3)+1).Prime ∧ (4*(8320-3)+1).Prime)) (h5 : ¬ ((2*(8320-5)+1).Prime ∧ (12*(8320-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8320 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 285, 8034, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8321 (hr : ¬ 8321 % 3 = 2) (h1 : ¬ (2*(8321-2)+1).Prime) (h3 : ¬ ((2*(8321-3)+1).Prime ∧ (4*(8321-3)+1).Prime)) (h5 : ¬ ((2*(8321-5)+1).Prime ∧ (12*(8321-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8321 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8322 (hr : ¬ 8322 % 3 = 2) (h1 : ¬ (2*(8322-2)+1).Prime) (h3 : ¬ ((2*(8322-3)+1).Prime ∧ (4*(8322-3)+1).Prime)) (h5 : ¬ ((2*(8322-5)+1).Prime ∧ (12*(8322-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8322 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 75, 8246, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8323 (hr : ¬ 8323 % 3 = 2) (h1 : ¬ (2*(8323-2)+1).Prime) (h3 : ¬ ((2*(8323-3)+1).Prime ∧ (4*(8323-3)+1).Prime)) (h5 : ¬ ((2*(8323-5)+1).Prime ∧ (12*(8323-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8323 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 6, 8316, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8324 (hr : ¬ 8324 % 3 = 2) (h1 : ¬ (2*(8324-2)+1).Prime) (h3 : ¬ ((2*(8324-3)+1).Prime ∧ (4*(8324-3)+1).Prime)) (h5 : ¬ ((2*(8324-5)+1).Prime ∧ (12*(8324-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8324 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8325 (hr : ¬ 8325 % 3 = 2) (h1 : ¬ (2*(8325-2)+1).Prime) (h3 : ¬ ((2*(8325-3)+1).Prime ∧ (4*(8325-3)+1).Prime)) (h5 : ¬ ((2*(8325-5)+1).Prime ∧ (12*(8325-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8325 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 41, 8283, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8326 (hr : ¬ 8326 % 3 = 2) (h1 : ¬ (2*(8326-2)+1).Prime) (h3 : ¬ ((2*(8326-3)+1).Prime ∧ (4*(8326-3)+1).Prime)) (h5 : ¬ ((2*(8326-5)+1).Prime ∧ (12*(8326-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8326 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8327 (hr : ¬ 8327 % 3 = 2) (h1 : ¬ (2*(8327-2)+1).Prime) (h3 : ¬ ((2*(8327-3)+1).Prime ∧ (4*(8327-3)+1).Prime)) (h5 : ¬ ((2*(8327-5)+1).Prime ∧ (12*(8327-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8327 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8328 (hr : ¬ 8328 % 3 = 2) (h1 : ¬ (2*(8328-2)+1).Prime) (h3 : ¬ ((2*(8328-3)+1).Prime ∧ (4*(8328-3)+1).Prime)) (h5 : ¬ ((2*(8328-5)+1).Prime ∧ (12*(8328-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8328 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd ⟨by norm_num, by norm_num⟩ h3
private theorem exists_8329 (hr : ¬ 8329 % 3 = 2) (h1 : ¬ (2*(8329-2)+1).Prime) (h3 : ¬ ((2*(8329-3)+1).Prime ∧ (4*(8329-3)+1).Prime)) (h5 : ¬ ((2*(8329-5)+1).Prime ∧ (12*(8329-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8329 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 48, 8280, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8330 (hr : ¬ 8330 % 3 = 2) (h1 : ¬ (2*(8330-2)+1).Prime) (h3 : ¬ ((2*(8330-3)+1).Prime ∧ (4*(8330-3)+1).Prime)) (h5 : ¬ ((2*(8330-5)+1).Prime ∧ (12*(8330-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8330 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8331 (hr : ¬ 8331 % 3 = 2) (h1 : ¬ (2*(8331-2)+1).Prime) (h3 : ¬ ((2*(8331-3)+1).Prime ∧ (4*(8331-3)+1).Prime)) (h5 : ¬ ((2*(8331-5)+1).Prime ∧ (12*(8331-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8331 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 120, 8210, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8332 (hr : ¬ 8332 % 3 = 2) (h1 : ¬ (2*(8332-2)+1).Prime) (h3 : ¬ ((2*(8332-3)+1).Prime ∧ (4*(8332-3)+1).Prime)) (h5 : ¬ ((2*(8332-5)+1).Prime ∧ (12*(8332-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8332 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8333 (hr : ¬ 8333 % 3 = 2) (h1 : ¬ (2*(8333-2)+1).Prime) (h3 : ¬ ((2*(8333-3)+1).Prime ∧ (4*(8333-3)+1).Prime)) (h5 : ¬ ((2*(8333-5)+1).Prime ∧ (12*(8333-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8333 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8334 (hr : ¬ 8334 % 3 = 2) (h1 : ¬ (2*(8334-2)+1).Prime) (h3 : ¬ ((2*(8334-3)+1).Prime ∧ (4*(8334-3)+1).Prime)) (h5 : ¬ ((2*(8334-5)+1).Prime ∧ (12*(8334-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8334 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 8, 8325, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8335 (hr : ¬ 8335 % 3 = 2) (h1 : ¬ (2*(8335-2)+1).Prime) (h3 : ¬ ((2*(8335-3)+1).Prime ∧ (4*(8335-3)+1).Prime)) (h5 : ¬ ((2*(8335-5)+1).Prime ∧ (12*(8335-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8335 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd ⟨by norm_num, by norm_num⟩ h5
private theorem exists_8336 (hr : ¬ 8336 % 3 = 2) (h1 : ¬ (2*(8336-2)+1).Prime) (h3 : ¬ ((2*(8336-3)+1).Prime ∧ (4*(8336-3)+1).Prime)) (h5 : ¬ ((2*(8336-5)+1).Prime ∧ (12*(8336-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8336 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8337 (hr : ¬ 8337 % 3 = 2) (h1 : ¬ (2*(8337-2)+1).Prime) (h3 : ¬ ((2*(8337-3)+1).Prime ∧ (4*(8337-3)+1).Prime)) (h5 : ¬ ((2*(8337-5)+1).Prime ∧ (12*(8337-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8337 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 6, 8330, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8338 (hr : ¬ 8338 % 3 = 2) (h1 : ¬ (2*(8338-2)+1).Prime) (h3 : ¬ ((2*(8338-3)+1).Prime ∧ (4*(8338-3)+1).Prime)) (h5 : ¬ ((2*(8338-5)+1).Prime ∧ (12*(8338-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8338 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by norm_num) h1
private theorem exists_8339 (hr : ¬ 8339 % 3 = 2) (h1 : ¬ (2*(8339-2)+1).Prime) (h3 : ¬ ((2*(8339-3)+1).Prime ∧ (4*(8339-3)+1).Prime)) (h5 : ¬ ((2*(8339-5)+1).Prime ∧ (12*(8339-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8339 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_8340 (hr : ¬ 8340 % 3 = 2) (h1 : ¬ (2*(8340-2)+1).Prime) (h3 : ¬ ((2*(8340-3)+1).Prime ∧ (4*(8340-3)+1).Prime)) (h5 : ¬ ((2*(8340-5)+1).Prime ∧ (12*(8340-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8340 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 15, 8324, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8341 (hr : ¬ 8341 % 3 = 2) (h1 : ¬ (2*(8341-2)+1).Prime) (h3 : ¬ ((2*(8341-3)+1).Prime ∧ (4*(8341-3)+1).Prime)) (h5 : ¬ ((2*(8341-5)+1).Prime ∧ (12*(8341-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8341 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  ⟨1, 114, 8226, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8342 (hr : ¬ 8342 % 3 = 2) (h1 : ¬ (2*(8342-2)+1).Prime) (h3 : ¬ ((2*(8342-3)+1).Prime ∧ (4*(8342-3)+1).Prime)) (h5 : ¬ ((2*(8342-5)+1).Prime ∧ (12*(8342-5)+1).Prime)) : ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8342 ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime :=
  absurd (by decide) hr
private theorem exists_block_8193_8212 (n : ℕ) (hlo : 8193 ≤ n) (hhi : n ≤ 8212) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  interval_cases n
  · exact exists_8193 hr hp1 hp3 hp5
  · exact exists_8194 hr hp1 hp3 hp5
  · exact exists_8195 hr hp1 hp3 hp5
  · exact exists_8196 hr hp1 hp3 hp5
  · exact exists_8197 hr hp1 hp3 hp5
  · exact exists_8198 hr hp1 hp3 hp5
  · exact exists_8199 hr hp1 hp3 hp5
  · exact exists_8200 hr hp1 hp3 hp5
  · exact exists_8201 hr hp1 hp3 hp5
  · exact exists_8202 hr hp1 hp3 hp5
  · exact exists_8203 hr hp1 hp3 hp5
  · exact exists_8204 hr hp1 hp3 hp5
  · exact exists_8205 hr hp1 hp3 hp5
  · exact exists_8206 hr hp1 hp3 hp5
  · exact exists_8207 hr hp1 hp3 hp5
  · exact exists_8208 hr hp1 hp3 hp5
  · exact exists_8209 hr hp1 hp3 hp5
  · exact exists_8210 hr hp1 hp3 hp5
  · exact exists_8211 hr hp1 hp3 hp5
  · exact exists_8212 hr hp1 hp3 hp5
private theorem exists_block_8213_8232 (n : ℕ) (hlo : 8213 ≤ n) (hhi : n ≤ 8232) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  interval_cases n
  · exact exists_8213 hr hp1 hp3 hp5
  · exact exists_8214 hr hp1 hp3 hp5
  · exact exists_8215 hr hp1 hp3 hp5
  · exact exists_8216 hr hp1 hp3 hp5
  · exact exists_8217 hr hp1 hp3 hp5
  · exact exists_8218 hr hp1 hp3 hp5
  · exact exists_8219 hr hp1 hp3 hp5
  · exact exists_8220 hr hp1 hp3 hp5
  · exact exists_8221 hr hp1 hp3 hp5
  · exact exists_8222 hr hp1 hp3 hp5
  · exact exists_8223 hr hp1 hp3 hp5
  · exact exists_8224 hr hp1 hp3 hp5
  · exact exists_8225 hr hp1 hp3 hp5
  · exact exists_8226 hr hp1 hp3 hp5
  · exact exists_8227 hr hp1 hp3 hp5
  · exact exists_8228 hr hp1 hp3 hp5
  · exact exists_8229 hr hp1 hp3 hp5
  · exact exists_8230 hr hp1 hp3 hp5
  · exact exists_8231 hr hp1 hp3 hp5
  · exact exists_8232 hr hp1 hp3 hp5
private theorem exists_block_8233_8252 (n : ℕ) (hlo : 8233 ≤ n) (hhi : n ≤ 8252) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  interval_cases n
  · exact exists_8233 hr hp1 hp3 hp5
  · exact exists_8234 hr hp1 hp3 hp5
  · exact exists_8235 hr hp1 hp3 hp5
  · exact exists_8236 hr hp1 hp3 hp5
  · exact exists_8237 hr hp1 hp3 hp5
  · exact exists_8238 hr hp1 hp3 hp5
  · exact exists_8239 hr hp1 hp3 hp5
  · exact exists_8240 hr hp1 hp3 hp5
  · exact exists_8241 hr hp1 hp3 hp5
  · exact exists_8242 hr hp1 hp3 hp5
  · exact exists_8243 hr hp1 hp3 hp5
  · exact exists_8244 hr hp1 hp3 hp5
  · exact exists_8245 hr hp1 hp3 hp5
  · exact exists_8246 hr hp1 hp3 hp5
  · exact exists_8247 hr hp1 hp3 hp5
  · exact exists_8248 hr hp1 hp3 hp5
  · exact exists_8249 hr hp1 hp3 hp5
  · exact exists_8250 hr hp1 hp3 hp5
  · exact exists_8251 hr hp1 hp3 hp5
  · exact exists_8252 hr hp1 hp3 hp5
private theorem exists_block_8253_8272 (n : ℕ) (hlo : 8253 ≤ n) (hhi : n ≤ 8272) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  interval_cases n
  · exact exists_8253 hr hp1 hp3 hp5
  · exact exists_8254 hr hp1 hp3 hp5
  · exact exists_8255 hr hp1 hp3 hp5
  · exact exists_8256 hr hp1 hp3 hp5
  · exact exists_8257 hr hp1 hp3 hp5
  · exact exists_8258 hr hp1 hp3 hp5
  · exact exists_8259 hr hp1 hp3 hp5
  · exact exists_8260 hr hp1 hp3 hp5
  · exact exists_8261 hr hp1 hp3 hp5
  · exact exists_8262 hr hp1 hp3 hp5
  · exact exists_8263 hr hp1 hp3 hp5
  · exact exists_8264 hr hp1 hp3 hp5
  · exact exists_8265 hr hp1 hp3 hp5
  · exact exists_8266 hr hp1 hp3 hp5
  · exact exists_8267 hr hp1 hp3 hp5
  · exact exists_8268 hr hp1 hp3 hp5
  · exact exists_8269 hr hp1 hp3 hp5
  · exact exists_8270 hr hp1 hp3 hp5
  · exact exists_8271 hr hp1 hp3 hp5
  · exact exists_8272 hr hp1 hp3 hp5
private theorem exists_block_8273_8292 (n : ℕ) (hlo : 8273 ≤ n) (hhi : n ≤ 8292) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  interval_cases n
  · exact exists_8273 hr hp1 hp3 hp5
  · exact exists_8274 hr hp1 hp3 hp5
  · exact exists_8275 hr hp1 hp3 hp5
  · exact exists_8276 hr hp1 hp3 hp5
  · exact exists_8277 hr hp1 hp3 hp5
  · exact exists_8278 hr hp1 hp3 hp5
  · exact exists_8279 hr hp1 hp3 hp5
  · exact exists_8280 hr hp1 hp3 hp5
  · exact exists_8281 hr hp1 hp3 hp5
  · exact exists_8282 hr hp1 hp3 hp5
  · exact exists_8283 hr hp1 hp3 hp5
  · exact exists_8284 hr hp1 hp3 hp5
  · exact exists_8285 hr hp1 hp3 hp5
  · exact exists_8286 hr hp1 hp3 hp5
  · exact exists_8287 hr hp1 hp3 hp5
  · exact exists_8288 hr hp1 hp3 hp5
  · exact exists_8289 hr hp1 hp3 hp5
  · exact exists_8290 hr hp1 hp3 hp5
  · exact exists_8291 hr hp1 hp3 hp5
  · exact exists_8292 hr hp1 hp3 hp5
private theorem exists_block_8293_8312 (n : ℕ) (hlo : 8293 ≤ n) (hhi : n ≤ 8312) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  interval_cases n
  · exact exists_8293 hr hp1 hp3 hp5
  · exact exists_8294 hr hp1 hp3 hp5
  · exact exists_8295 hr hp1 hp3 hp5
  · exact exists_8296 hr hp1 hp3 hp5
  · exact exists_8297 hr hp1 hp3 hp5
  · exact exists_8298 hr hp1 hp3 hp5
  · exact exists_8299 hr hp1 hp3 hp5
  · exact exists_8300 hr hp1 hp3 hp5
  · exact exists_8301 hr hp1 hp3 hp5
  · exact exists_8302 hr hp1 hp3 hp5
  · exact exists_8303 hr hp1 hp3 hp5
  · exact exists_8304 hr hp1 hp3 hp5
  · exact exists_8305 hr hp1 hp3 hp5
  · exact exists_8306 hr hp1 hp3 hp5
  · exact exists_8307 hr hp1 hp3 hp5
  · exact exists_8308 hr hp1 hp3 hp5
  · exact exists_8309 hr hp1 hp3 hp5
  · exact exists_8310 hr hp1 hp3 hp5
  · exact exists_8311 hr hp1 hp3 hp5
  · exact exists_8312 hr hp1 hp3 hp5
private theorem exists_block_8313_8332 (n : ℕ) (hlo : 8313 ≤ n) (hhi : n ≤ 8332) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  interval_cases n
  · exact exists_8313 hr hp1 hp3 hp5
  · exact exists_8314 hr hp1 hp3 hp5
  · exact exists_8315 hr hp1 hp3 hp5
  · exact exists_8316 hr hp1 hp3 hp5
  · exact exists_8317 hr hp1 hp3 hp5
  · exact exists_8318 hr hp1 hp3 hp5
  · exact exists_8319 hr hp1 hp3 hp5
  · exact exists_8320 hr hp1 hp3 hp5
  · exact exists_8321 hr hp1 hp3 hp5
  · exact exists_8322 hr hp1 hp3 hp5
  · exact exists_8323 hr hp1 hp3 hp5
  · exact exists_8324 hr hp1 hp3 hp5
  · exact exists_8325 hr hp1 hp3 hp5
  · exact exists_8326 hr hp1 hp3 hp5
  · exact exists_8327 hr hp1 hp3 hp5
  · exact exists_8328 hr hp1 hp3 hp5
  · exact exists_8329 hr hp1 hp3 hp5
  · exact exists_8330 hr hp1 hp3 hp5
  · exact exists_8331 hr hp1 hp3 hp5
  · exact exists_8332 hr hp1 hp3 hp5
private theorem exists_block_8333_8342 (n : ℕ) (hlo : 8333 ≤ n) (hhi : n ≤ 8342) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  interval_cases n
  · exact exists_8333 hr hp1 hp3 hp5
  · exact exists_8334 hr hp1 hp3 hp5
  · exact exists_8335 hr hp1 hp3 hp5
  · exact exists_8336 hr hp1 hp3 hp5
  · exact exists_8337 hr hp1 hp3 hp5
  · exact exists_8338 hr hp1 hp3 hp5
  · exact exists_8339 hr hp1 hp3 hp5
  · exact exists_8340 hr hp1 hp3 hp5
  · exact exists_8341 hr hp1 hp3 hp5
  · exact exists_8342 hr hp1 hp3 hp5

private theorem exists_of_range (n : ℕ) (hn : 8192 < n) (hN : n ≤ 8342) (hr : ¬ n % 3 = 2) (hp1 : ¬ (2*(n-2)+1).Prime) (hp3 : ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime)) (hp5 : ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime)) :
    ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime := by
  rcases Nat.lt_or_ge n 8213 with h8213 | h8213
  · exact exists_block_8193_8212 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h8213) hr hp1 hp3 hp5
  rcases Nat.lt_or_ge n 8233 with h8233 | h8233
  · exact exists_block_8213_8232 n h8213 (Nat.lt_succ_iff.mp h8233) hr hp1 hp3 hp5
  rcases Nat.lt_or_ge n 8253 with h8253 | h8253
  · exact exists_block_8233_8252 n h8233 (Nat.lt_succ_iff.mp h8253) hr hp1 hp3 hp5
  rcases Nat.lt_or_ge n 8273 with h8273 | h8273
  · exact exists_block_8253_8272 n h8253 (Nat.lt_succ_iff.mp h8273) hr hp1 hp3 hp5
  rcases Nat.lt_or_ge n 8293 with h8293 | h8293
  · exact exists_block_8273_8292 n h8273 (Nat.lt_succ_iff.mp h8293) hr hp1 hp3 hp5
  rcases Nat.lt_or_ge n 8313 with h8313 | h8313
  · exact exists_block_8293_8312 n h8293 (Nat.lt_succ_iff.mp h8313) hr hp1 hp3 hp5
  rcases Nat.lt_or_ge n 8333 with h8333 | h8333
  · exact exists_block_8313_8332 n h8313 (Nat.lt_succ_iff.mp h8333) hr hp1 hp3 hp5
  exact exists_block_8333_8342 n h8333 hN hr hp1 hp3 hp5

def H1 : Prop :=
  ∀ n : ℕ, 8192 < n → n ≤ 8342 → ¬ n % 3 = 2 →
  ¬ (2*(n-2)+1).Prime → ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime) →
  ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime) →
  ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 8342 < n → ¬ n % 3 = 2 →
  ¬ (2*(n-2)+1).Prime → ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime) →
  ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime) →
  ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime

theorem H1_holds : H1 := by
  intro n hn hN hr hp1 hp3 hp5
  exact exists_of_range n hn hN hr hp1 hp3 hp5

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hn hr hp1 hp3 hp5
  rcases Nat.lt_or_ge 8342 n with h | h
  · exact h2 n h hr hp1 hp3 hp5
  · exact h1 n hn h hr hp1 hp3 hp5

end OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1_H3_R1
