import OMAReductions.R_oeis_a217157_R1_H3_R1
-- Credit: @aniket-yamle
namespace OMA.R_oeis_a217157_R1_H3_R1_H2_R1
open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1_H3_R1 (digit_eq low_digit)

/-- The remaining classes whose members are divisible by five. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([705,745] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

/-- The three remaining classes whose members are coprime to five. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([626,681,746] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

section

private theorem from_certificate {u v a m code : ℕ}
    (hc : (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) u v a code = true) (hm : m ≡ a [MOD v]) (ha : a ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((u*m)^k) := by
  let k := code/16
  let i := code%16
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at hc
  obtain ⟨h1,h15,hdiv,hlen,heq⟩ := of_decide_eq_true hc
  have cong : (u*m)^k ≡ (u*a)^k [MOD 10^(i+2)] := by
    rw [mul_pow, mul_pow]
    exact ((hm.pow k).mul_left' (u^k)).of_dvd hdiv
  have hlen' : i+1 < (Nat.digits 10 ((u*m)^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide)]
    exact hlen.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _)
  refine ⟨k,h1,h15,i,hlen',?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hlen',
    low_digit _ _ (i+2) i cong (by omega), low_digit _ _ (i+2) (i+1) cong (by omega)]
  exact heq

set_option maxRecDepth 8192 in
private theorem part_695_0 {t : ℕ} (lo : 0 ≤ t) (hi : t < 32) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 5 12800 (139 + 200*t) c = true := by
  let codes : List ℕ := [150, 51, 165, 117, 167, 51, 149, 84, 181, 51, 118, 181, 102, 51, 199, 84, 167, 51, 151, 117, 214, 51, 149, 84, 181, 51, 165, 150, 102, 51, 199, 84]
  have h : (codes.zipIdx 0).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 5 12800 (139 + 200*z.2) z.1) = true := by decide +kernel
  have hj : t-0 < codes.length := by change t-0 < 32; omega
  let c := codes[t-0]
  have mem : (c,t) ∈ codes.zipIdx 0 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_695_32 {t : ℕ} (lo : 32 ≤ t) (hi : t < 64) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 5 12800 (139 + 200*t) c = true := by
  let codes : List ℕ := [150, 51, 165, 117, 167, 51, 149, 84, 181, 51, 118, 151, 102, 51, 151, 84, 167, 51, 165, 117, 214, 51, 149, 84, 181, 51, 165, 119, 102, 51, 199, 84]
  have h : (codes.zipIdx 32).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 5 12800 (139 + 200*z.2) z.1) = true := by decide +kernel
  have hj : t-32 < codes.length := by change t-32 < 32; omega
  let c := codes[t-32]
  have mem : (c,t) ∈ codes.zipIdx 32 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

theorem ending_695 {n : ℕ} (hn : n % 1000 = 695) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let t := n/1000%64
  have ht : t < 64 := Nat.mod_lt _ (by decide)
  have cert : ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 5 12800 (139 + 200*t) c = true := by
    by_cases h0 : t < 32
    · exact part_695_0 (by omega) h0
    exact part_695_32 (by omega) ht
  obtain ⟨c,hc⟩ := cert
  have hm : n/5 ≡ 139+200*t [MOD 12800] := by
    change (n/5)%12800 = (139+200*t)%12800
    dsimp [t]
    omega
  have ha : 139+200*t ≤ n/5 := by dsimp [t]; omega
  have hn' : 5*(n/5) = n := by omega
  simpa only [hn'] using from_certificate hc hm ha

set_option maxRecDepth 8192 in
private theorem part_725_0 {t : ℕ} (lo : 0 ≤ t) (hi : t < 32) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 87, 86, 69, 183, 85, 70, 69, 152, 118, 85, 69, 117, 117, 70, 69, 85, 153, 88, 69, 86, 85, 70, 69, 121, 89, 85, 69, 103]
  have h : (codes.zipIdx 0).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-0 < codes.length := by change t-0 < 32; omega
  let c := codes[t-0]
  have mem : (c,t) ∈ codes.zipIdx 0 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_32 {t : ℕ} (lo : 32 ≤ t) (hi : t < 64) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [88, 70, 69, 85, 89, 86, 69, 89, 85, 70, 69, 122, 118, 85, 69, 117, 105, 70, 69, 85, 170, 101, 69, 86, 85, 70, 69, 106, 167, 85, 69, 88]
  have h : (codes.zipIdx 32).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-32 < codes.length := by change t-32 < 32; omega
  let c := codes[t-32]
  have mem : (c,t) ∈ codes.zipIdx 32 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_64 {t : ℕ} (lo : 64 ≤ t) (hi : t < 96) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 87, 86, 69, 122, 85, 70, 69, 89, 105, 85, 69, 117, 117, 70, 69, 85, 106, 101, 69, 86, 85, 70, 69, 150, 88, 85, 69, 103]
  have h : (codes.zipIdx 64).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-64 < codes.length := by change t-64 < 32; omega
  let c := codes[t-64]
  have mem : (c,t) ∈ codes.zipIdx 64 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_96 {t : ℕ} (lo : 96 ≤ t) (hi : t < 128) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [106, 70, 69, 85, 103, 86, 69, 120, 85, 70, 69, 105, 118, 85, 69, 105, 89, 70, 69, 85, 89, 101, 69, 86, 85, 70, 69, 88, 167, 85, 69, 89]
  have h : (codes.zipIdx 96).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-96 < codes.length := by change t-96 < 32; omega
  let c := codes[t-96]
  have mem : (c,t) ∈ codes.zipIdx 96 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_128 {t : ℕ} (lo : 128 ≤ t) (hi : t < 160) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 87, 86, 69, 121, 85, 70, 69, 106, 118, 85, 69, 117, 106, 70, 69, 85, 169, 88, 69, 86, 85, 70, 69, 122, 153, 85, 69, 103]
  have h : (codes.zipIdx 128).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-128 < codes.length := by change t-128 < 32; omega
  let c := codes[t-128]
  have mem : (c,t) ∈ codes.zipIdx 128 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_160 {t : ℕ} (lo : 160 ≤ t) (hi : t < 192) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [88, 70, 69, 85, 103, 86, 69, 138, 85, 70, 69, 89, 118, 85, 69, 117, 105, 70, 69, 85, 181, 101, 69, 86, 85, 70, 69, 120, 106, 85, 69, 88]
  have h : (codes.zipIdx 160).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-160 < codes.length := by change t-160 < 32; omega
  let c := codes[t-160]
  have mem : (c,t) ∈ codes.zipIdx 160 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_192 {t : ℕ} (lo : 192 ≤ t) (hi : t < 224) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 87, 86, 69, 169, 85, 70, 69, 218, 89, 85, 69, 89, 117, 70, 69, 85, 122, 101, 69, 86, 85, 70, 69, 150, 88, 85, 69, 103]
  have h : (codes.zipIdx 192).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-192 < codes.length := by change t-192 < 32; omega
  let c := codes[t-192]
  have mem : (c,t) ∈ codes.zipIdx 192 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_224 {t : ℕ} (lo : 224 ≤ t) (hi : t < 256) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 103, 86, 69, 120, 85, 70, 69, 105, 106, 85, 69, 105, 117, 70, 69, 85, 181, 101, 69, 86, 85, 70, 69, 88, 167, 85, 69, 103]
  have h : (codes.zipIdx 224).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-224 < codes.length := by change t-224 < 32; omega
  let c := codes[t-224]
  have mem : (c,t) ∈ codes.zipIdx 224 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_256 {t : ℕ} (lo : 256 ≤ t) (hi : t < 288) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 87, 86, 69, 183, 85, 70, 69, 152, 118, 85, 69, 117, 117, 70, 69, 85, 153, 88, 69, 86, 85, 70, 69, 121, 89, 85, 69, 103]
  have h : (codes.zipIdx 256).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-256 < codes.length := by change t-256 < 32; omega
  let c := codes[t-256]
  have mem : (c,t) ∈ codes.zipIdx 256 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_288 {t : ℕ} (lo : 288 ≤ t) (hi : t < 320) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [88, 70, 69, 85, 89, 86, 69, 89, 85, 70, 69, 186, 118, 85, 69, 117, 105, 70, 69, 85, 170, 101, 69, 86, 85, 70, 69, 106, 167, 85, 69, 88]
  have h : (codes.zipIdx 288).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-288 < codes.length := by change t-288 < 32; omega
  let c := codes[t-288]
  have mem : (c,t) ∈ codes.zipIdx 288 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_320 {t : ℕ} (lo : 320 ≤ t) (hi : t < 352) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 87, 86, 69, 169, 85, 70, 69, 89, 105, 85, 69, 117, 117, 70, 69, 85, 106, 101, 69, 86, 85, 70, 69, 150, 88, 85, 69, 103]
  have h : (codes.zipIdx 320).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-320 < codes.length := by change t-320 < 32; omega
  let c := codes[t-320]
  have mem : (c,t) ∈ codes.zipIdx 320 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_352 {t : ℕ} (lo : 352 ≤ t) (hi : t < 384) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [106, 70, 69, 85, 103, 86, 69, 120, 85, 70, 69, 105, 118, 85, 69, 105, 89, 70, 69, 85, 89, 101, 69, 86, 85, 70, 69, 88, 167, 85, 69, 89]
  have h : (codes.zipIdx 352).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-352 < codes.length := by change t-352 < 32; omega
  let c := codes[t-352]
  have mem : (c,t) ∈ codes.zipIdx 352 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_384 {t : ℕ} (lo : 384 ≤ t) (hi : t < 416) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 87, 86, 69, 121, 85, 70, 69, 106, 118, 85, 69, 117, 106, 70, 69, 85, 169, 88, 69, 86, 85, 70, 69, 150, 153, 85, 69, 103]
  have h : (codes.zipIdx 384).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-384 < codes.length := by change t-384 < 32; omega
  let c := codes[t-384]
  have mem : (c,t) ∈ codes.zipIdx 384 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_416 {t : ℕ} (lo : 416 ≤ t) (hi : t < 448) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [88, 70, 69, 85, 103, 86, 69, 138, 85, 70, 69, 89, 118, 85, 69, 117, 105, 70, 69, 85, 181, 101, 69, 86, 85, 70, 69, 120, 106, 85, 69, 88]
  have h : (codes.zipIdx 416).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-416 < codes.length := by change t-416 < 32; omega
  let c := codes[t-416]
  have mem : (c,t) ∈ codes.zipIdx 416 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_448 {t : ℕ} (lo : 448 ≤ t) (hi : t < 480) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 87, 86, 69, 169, 85, 70, 69, 122, 89, 85, 69, 89, 117, 70, 69, 85, 181, 101, 69, 86, 85, 70, 69, 150, 88, 85, 69, 103]
  have h : (codes.zipIdx 448).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-448 < codes.length := by change t-448 < 32; omega
  let c := codes[t-448]
  have mem : (c,t) ∈ codes.zipIdx 448 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

set_option maxRecDepth 8192 in
private theorem part_725_480 {t : ℕ} (lo : 480 ≤ t) (hi : t < 512) :
    ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
  let codes : List ℕ := [117, 70, 69, 85, 103, 86, 69, 120, 85, 70, 69, 105, 106, 85, 69, 105, 117, 70, 69, 85, 181, 101, 69, 86, 85, 70, 69, 88, 167, 85, 69, 103]
  have h : (codes.zipIdx 480).all (fun z => (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*z.2) z.1) = true := by decide +kernel
  have hj : t-480 < codes.length := by change t-480 < 32; omega
  let c := codes[t-480]
  have mem : (c,t) ∈ codes.zipIdx 480 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, List.getElem?_eq_getElem hj⟩
  have hx := List.all_eq_true.mp h (c,t) mem
  exact ⟨c,hx⟩

theorem ending_725 {n : ℕ} (hn : n % 1000 = 725) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let t := n/1000%512
  have ht : t < 512 := Nat.mod_lt _ (by decide)
  have cert : ∃ c, (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) 25 20480 (29 + 40*t) c = true := by
    by_cases h0 : t < 32
    · exact part_725_0 (by omega) h0
    by_cases h32 : t < 64
    · exact part_725_32 (by omega) h32
    by_cases h64 : t < 96
    · exact part_725_64 (by omega) h64
    by_cases h96 : t < 128
    · exact part_725_96 (by omega) h96
    by_cases h128 : t < 160
    · exact part_725_128 (by omega) h128
    by_cases h160 : t < 192
    · exact part_725_160 (by omega) h160
    by_cases h192 : t < 224
    · exact part_725_192 (by omega) h192
    by_cases h224 : t < 256
    · exact part_725_224 (by omega) h224
    by_cases h256 : t < 288
    · exact part_725_256 (by omega) h256
    by_cases h288 : t < 320
    · exact part_725_288 (by omega) h288
    by_cases h320 : t < 352
    · exact part_725_320 (by omega) h320
    by_cases h352 : t < 384
    · exact part_725_352 (by omega) h352
    by_cases h384 : t < 416
    · exact part_725_384 (by omega) h384
    by_cases h416 : t < 448
    · exact part_725_416 (by omega) h416
    by_cases h448 : t < 480
    · exact part_725_448 (by omega) h448
    exact part_725_480 (by omega) ht
  obtain ⟨c,hc⟩ := cert
  have hm : n/25 ≡ 29+40*t [MOD 20480] := by
    change (n/25)%20480 = (29+40*t)%20480
    dsimp [t]
    omega
  have ha : 29+40*t ≤ n/25 := by dsimp [t]; omega
  have hn' : 25*(n/25) = n := by omega
  simpa only [hn'] using from_certificate hc hm ha

end

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1_H3_R1.H2 := by
  intro h5 hother n hn h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h
  · exact hother n hn (by simp [h])
  · exact hother n hn (by simp [h])
  · exact ending_695 h
  · exact h5 n hn (by simp [h])
  · exact ending_725 h
  · exact h5 n hn (by simp [h])
  · exact hother n hn (by simp [h])
end OMA.R_oeis_a217157_R1_H3_R1_H2_R1
