import OMAReductions.R_oeis_a372030_R2_H2_R1

-- Credit: @a458312

/-!
## A kernel-checked certificate for the small prefixes of A372030

The seed is a candidate table in base 4096. Digit zero is unused.
Each subsequent digit stores one term of the sequence, starting with 1.
The seed is just a witness. Every row is verified against the defining
minimum. M is a bit set of the labels used so far, with zero also set.
The low x bits of M OR (M shifted right by d) are all ones precisely
when all smaller positive choices have been excluded. The next mask adds
the two fresh terms. The trace also verifies a sum inequality at every
length from 249 through 1150.
-/

namespace Above
open OMA.S_oeis_a372030 Finset
noncomputable section
def absSum (n : ℕ) : ℤ := ∑ i ∈ Icc 1 n, |61*(a (2*i):ℤ)-98*i|

end
end Above

namespace Above
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset
def table (b i : ℕ) := (b >>> (12*i)) % 4096

def nextMask (M x d : ℕ) : ℕ := M ||| (2^x) ||| (2^(x+d))

def rowCheck (M x d : ℕ) : Bool :=
  decide (0 < x ∧ M.testBit x = false ∧ M.testBit (x+d) = false ∧
    (M ||| (M >>> d)) % 2^x = 2^x-1)

def traceMean (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, i, M, D =>
    let x := f (2*i)
    let d := f i
    let D' := D + ((61:ℤ)*x-98*i).natAbs
    rowCheck M x d && (f (2*i+1) == x+d) &&
      decide (i < 249 ∨ 100*D' ≤ 61*((49*i)/61)^2) &&
      traceMean f n (i+1) (nextMask M x d) D'

def seed : ℕ := 0xad5736c9f735ad0734d7d732ac8731c8f72bac472cde1728ac072ac88729abb727d68726ab7725c7f724ab2721e0271daaf71fc7471eaa871bd4f719aa2716c64714a9d713db2711a99710c5670ca9470fd3470aa8e70bc51709a8b707de7705a84704c42702a82700d1e6fea7c6fdc3b6fca796fbd866faa756f8c2f6f5a6f6f4d086f3a6a6f1c256f0a676efda16eea606eac166e8a5e6e9ce96e6a526e4c0a6dfa516ded4b6dda496dcc036dba4a6d9cd66d8a436d7bf46d5a3c6d3d8d6d2a386d0beb6cfa376cdcbb6cba326ccbde6c7a2c6c9d206c5a286c4bd46c3a226c2ca66bfa1f6c0bcb6bea186bad3a6b8a126b5bbc6b4a0b6b1c8b6b0a076aebb46afa056adcee6aa9ff6a9ba36a79f66a5c736a49f16a3b9a6a09ef69fd2169c9e869bb8f69a9e5699c5e6989e0695b876969dc692cba6919d7690b7c68f9d668ec4768d9d168bb6e6899cb688cd56869c4683b626819c067ec2b67c9bd67db5467b9b4679c876789b0677b486749a9672c116709a7671b3c66c9a466fcc466a99c669b3366899b667bfb666993663b28661994665c5866098b65db1a657985658be8656981655b1865497d653c6d651979650b0964c97664ebc864a96c648afb646969647c24643961641af164095d63ebb363d95a63cae663b95763ac4f638951637ade635950634b99633949632ace62e946630bf562d939626ac962c93c628b88625936624abc623932621c0661e92c61faad61b92661ab6861991e616aa361491d613bbd610919612a9b60d91760cb5160a90e609a8d60890b607bf9606907605a80601900600b3d5ff8fb5fca7b5fd8f85fab925f98f35f7a6d5f58ee5f4b255f28e95f1a625ef8e25ecba55ea8e05eba555e98d75e5b0a5e48d35e3a455df8cd5e0b585de8c85dca395da8c35d9af25d78c15d6a335d58bb5d3b865d28b85d1a2a5d08b45ceadc5cc8b05cba1e5ca8a65c5b205c48a25c3a115c28a45c1ac35c089d5bfa085bd8965b9b3f5b888f5b59f75b388b5b2aa95b18885b09ea5ab8835aeaf85aa87d5a99df5a78765a6a915a38775a59d85a286e59fb3159e86a59c9ce59d86659ba7a59a85f5969c1594858590abe58d8555919b258c84e58ba5f58a84b5899a6584848588ad65818425839a158283d57fa4657c83a57d99257b833579a9257882d57598957482b572a3157182656f97f56e82356dabd56c81e56b97456881b569a1b567816565968562810561a6456080c55e95f55d80655aa005598015589565577ff554a775537fa55294454d7f154c9e954b7ed54993a5467e8545a305447e55439315427e15419d053d7d853992553c7d653ba5d5387d053791b5367ce5349bc5327c752f9145307c452d9fe52c7be52a9055297ba5279a05237b35228f95217b0520a0f51d7ad51e8ed5197a55189845167a05158dc51379d5149cd51279650f8d950e79250c96e50a79050b8cc50978b5079ed5067835008bc50277f50195c4ff77e4fe8ba4fd77a4fb9954f97704f78a84f676c4f493d4f076a4f38a04ef7614eb9a34e975c4ea8934e675d4e892b4e47564e388a4e27504df96a4dd74e4de8804dc7494db9134da7444d88744d77404d69904d173b4d38694cf7374ce8f54cc72e4cd8614c87304c993b4c67224c28544c57204c18e34be71a4bc8444b97154b89424b77124b68394b370d4b28cb4b07084af82f4ae7014ad9084ac6ff4aa8244a86f94a68b14a46f74a581a4a36f24a29224a16ed49f80d49b6e749a8994986e34978054966e04958da4946da4917f74906d148c8824896ce4887ec4876ca4868df4846c64837e34826c148086747b6bc47c7d44796b747a8a34776b24767cb4746ac4728514716a84707c346f6a646d8ca46a6a246b7b746869e46983c4676974657ac46369346287546168745979c45868445782245667f45379345567a45287945167544e78f45067644c80a44a66d44978244866b44584044366444277344165f4407f343e65e43d76743c65943b85d43a65243775b43564d4337de43464943075343264542f81142e63f42b74542a6394277bf42463142173942062f41e81541d62b41c72f41a6274197ab41862241672341361d4127dd41061840e71840f61140b79140a60e40970e40860b4077f64056044047064036024007783fe5fb3fc6f63fb5f63fa7a93f65ee3f56ec3f35ed3f27643f05e63ee6e13ed5e23eb7b23ea5dd3e86d63e75d83e27513e65d43e16c83df5cd3de77b3dd5c93db6bd3d95c73da7333d75be3d36b63d65bc3d278d3d15b73d06ab3cf5b63ce71c3ca5ac3c769d3c65a83c474d3c55a43c26943c15a03bf7033be5973bb68a3b95983b874c3b758f3b66803b458e3b06eb3af5863ae6733ac5853ab7173a75803a96623a65773a56d43a35733a265c3a15703a072d39f56a39c64b3975643986b939655f39464239255b3916e539055638d63638c55038a6a138954a38562a3835483846e238054038262037f53f37e68c37d53a37b6153795353786b337652e37560336e52b37366e36d5283715fe36c51f3696bb36851c36a5f036651736365b3645113605e735f50d35e68235d50835a5db3595053586443564fc3515cf34e4fa35068534d4f534c5c634b4f134a6293474ed3485ba3464e534364f3414e13425af3404d933b60f3394d43375a13364d033565a3334cb3345953304c732f5f832e4c332d59232c4c432a61c3294bd32857e3244b53225e13204b131f57631e4ab31d61731a4a931c5663174a03165c831349d3145633124993115e830d49230c54f30848f30a5ad30748e30b5473054853045f330247f30053e2ff47e2fe5992fc4782fa5332f84732f65bb2f546c2f25262f04662ed57a2ec45f2ea51b2eb45e2e85b42e745a2e65102e54542e155c2df44f2e35032de44b2dd5872da4442d94f82d843f2d554e2d44382d04ee2d24362cf5932ce4312cb4e02c942d2c85312c44262c34d52c24222c05552bf41f2be4ca2bd4172ba51a2b84152b94c02b74112b65512b340c2b24b42b14062af5042ae4022ac4a72a93ff2ab5242a83f72a549e2a43f42a34ec2a23ef2a049329f3e929b5252993e529a48a2983e42974d22943dc29347d2913d82904f228f3d428d46e28b3c92894bb2873cb2864642853c32844e72833ba27e45d2803bd27f49c2793b227844d2773b12764ba2723ad2754472733a827148d2703a426e43926c39d26a4bf26839a26942926139926747526038f25f42525e38b25d48b25c38625b41b25938125445c25537c25340d25237725048124e37224d40124c36f24b4462493672453f924636524445b2433612413ec24035b23d42c23c35723a3e023835423946023734f2353d523234923141422e34422d3cc22c33e22842822733f22a3c022433a2263fd22233221f3b522132b21e42321b32621a3aa2193212163e321431b21239b2103192113f820f31520e39320c31020b3cd20a3092063872053062043f120030320237a1ff2fb1fc3b31f92f91fb3741f82f41f73c81f52ef1f636b1f32e91ef39e1ee2e41ed35c1eb2e01ea3bc1e72dc1e83521e52d71e43881e22d31e13451dc2d11e03951d92cc1de33c1d82c71da3701d72bc1d23311d12bb1d038e1ce2b41cc3231cb2b01ca3551c92aa1c63181c52a71c43621be2a11c130f1bf29c1bd33d1b92951b83011b72921b63531b228a1b42f71b12881af3251ae2821ad2ee1ab2811aa3381a927b1a72e21a52741a230e19f26f19e2d619d26b19b3271972651982ca19626619a2f319525a1932c119225818e2fd18d24f18a2b51892511882db1862471852a61832421812f117f23f18029d17e23b17d2c617a23617928e1752301762cd17422b17327d16c22516e2ad16b22016a27a16821c1672c516621716526d16321316229616120d15d26215c20915b29e15a2031572561561fe15427c1521fa15124a14f1f414e28c14b1f214d23e1491ec1482631471e31402341451df13f26413c1dd13e22313a1d613b2481381d413721d1361cd1332571311c81322151301c712e22f12b1c212d2071291bb1272331251b51241fd1221b31212181201ac11e1f011d1a811b22911a1a31181e61171a011620111519c1141db11319410d20810c19110b1cf10918b1081e91071871051c31031821021f110117b0ff1ba0fe17c0fd1d30f91780fa1b00f71710f61d50f416d0f31a60f21690f11bc0ee1640ed1990ea1600eb1c00e81580e618c0e41530e31a40e01500df1840dd14a0dc1a10d61460d91770d51430d718f0d413d0d216f0d11390d01900cd1340cc15e0c712f0ca1700c512c0c91550c21230c11720bf11f0be14c0bd1190ba1590b81110b71420b61120b515f0b210a0b11350b01060ae1440ac1000aa12a0a90fb0a61410a50f50a411c0a30ef0a012809f0e909b11009d0e709a1260960e50991040950de09410e0910db0920f808e0d308d10f08b0cf08a0ec0880c80870fc0860c60830e20820c00800f007c0bc07f0da07e0b907b0e107a0b40780ce0770af0750d80720a80700c40710a706e0cb06d0a206c0bb06b09e0690c30680970650ab0630930620b306108f05f0a105a08c05d0ad05908505809805608105509c05107904f08904e07304d09004c06f04a07d04906a04608404506404107604306004007403d05c03e06703c05703a06603805303905e03605003505b03204803105203004702f05402d04202c04b02a03b02604402503402403f02303302003701e02b01d02e01a02801b02901702201802701602101501f01001c01301900e01400d01200a01100c00f00900b007008005006004003002001000

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem checked : table seed 1 = 1 ∧ traceMean (table seed) 1150 1 3 0 = true := by
  decide +kernel

end Above

namespace Above
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

/-- Bit zero is always set, as the greedy rule only uses positive candidates. -/
def matchesPrefix (i M : ℕ) := ∀ t : ℕ,
    M.testBit t = true ↔ t = 0 ∨ t ∈ terms (i-1)

lemma startMask : matchesPrefix 1 3 := by
  intro t
  change ((2:ℕ)^0 ||| 2^1).testBit t = true ↔ t = 0 ∨ t ∈ terms 0
  simp only [terms,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma row_valid {i M x : ℕ} (hi : 1 ≤ i) (hM : matchesPrefix i M)
    (good : rowCheck M x (a i) = true) :
    a (2*i) = x ∧ matchesPrefix (i+1) (nextMask M x (a i)) := by
  unfold rowCheck at good
  obtain ⟨hx,hl,hr,hmin⟩ := of_decide_eq_true good
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  have E := a_eq_terms_getD (n:=j+1) (k:=j) hi (by omega)
  rw [Nat.add_sub_cancel] at E
  have C : OMA.S_oeis_a372030.choose (terms j) (j+1) = x := by
    apply certified_choice
    · rw [← E]; exact a_pos hi
    · exact hx
    · intro h
      have := (hM x).mpr (.inr h)
      simp [hl] at this
    · rw [← E]
      intro h
      have := (hM _).mpr (.inr h)
      simp [hr] at this
    · intro t ht
      rw [← E]
      have h := congrArg (fun m => Nat.testBit m t) hmin
      have ht' := List.mem_range.mp ht
      simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
        Nat.testBit_shiftRight,decide_eq_true ht',Bool.true_and,Bool.or_eq_true] at h
      rw [hM,hM] at h
      rw [add_comm (a (j+1)) t] at h
      rcases h with (h|h)|(h|h)
      · exact .inl h
      · exact .inr (.inl h)
      · left; omega
      · exact .inr (.inr h)
  constructor
  · rw [a_even_eq_choose hi,Nat.add_sub_cancel,C]
  intro t
  rw [Nat.add_sub_cancel,terms]
  have h := hM t
  rw [Nat.add_sub_cancel] at h
  simp only [C,← E,op,nextMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,h]
  rw [eq_comm (a:=x) (b:=t), eq_comm (a:=x+a (j+1)) (b:=t)]
  tauto

end
end Above

namespace Above
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

def inBudget (n : ℕ) : Prop :=
  100*absSum n ≤ 61*((↑(49*n/61 : ℕ):ℤ)^2)

lemma valid_trace (f : ℕ → ℕ) (n i M D : ℕ)
    (hi : 1 ≤ i) (hM : matchesPrefix i M)
    (hf : ∀ j, 1 ≤ j → j < 2*i → a j = f j)
    (hD : (D:ℤ) = absSum (i-1))
    (ok : traceMean f n i M D = true) :
    ∀ k : ℕ, 249 ≤ k → i ≤ k → k < i+n → inBudget k := by
  induction n generalizing i M D with
  | zero => intro k _ h h'; omega
  | succ n ih =>
    rw [traceMean] at ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hr,ht⟩,hd⟩,hn⟩ := ok
    have H := hf i hi (by omega)
    rw [← H] at hr hn ht
    obtain ⟨e,hm⟩ := row_valid hi hM hr
    have hh : ∀ j, 1 ≤ j → j < 2*(i+1) → a j = f j := by
      intro j hj hj'
      by_cases h : j < 2*i
      · exact hf j hj h
      rcases (by omega : j = 2*i ∨ j = 2*i+1) with rfl|rfl
      · exact e
      · rw [a_recurrence hi,e,ht]
    have dd : (↑(D + ((61:ℤ)*f (2*i)-98*i).natAbs):ℤ) = absSum i := by
      rw [Nat.cast_add,Int.natCast_natAbs,hD,← e]
      unfold absSum
      conv => rhs; arg 1; rw [← Nat.sub_add_cancel hi]
      rw [sum_Icc_succ_top (by omega : 1 ≤ i-1+1),Nat.sub_add_cancel hi]
    intro k hk hk' hk''
    by_cases h : k = i
    · subst k
      unfold inBudget
      rw [← dd]
      exact_mod_cast hd.resolve_left (by omega)
    · apply ih (i+1) _ _ (by omega) hm hh _ hn k hk (by omega) (by omega)
      rwa [Nat.add_sub_cancel]

theorem finite_mean (n : ℕ) (hl : 249 ≤ n) (hu : n ≤ 1150) : inBudget n := by
  apply valid_trace (table seed) 1150 1 3 0 (by decide) startMask _ _ checked.2
    n hl (by omega) (by omega)
  · intro j hj hj'
    rw [show j=1 by omega, a_one, checked.1]
  · simp [absSum]

end
end Above

theorem OMA.solution : OMA.R_oeis_a372030_R2_H2_R1.H2 := by
  intro n hl hu
  exact Above.finite_mean n hl hu
