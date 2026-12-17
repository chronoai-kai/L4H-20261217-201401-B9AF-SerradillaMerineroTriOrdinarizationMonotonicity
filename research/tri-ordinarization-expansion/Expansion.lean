import Target

namespace TriOrdinarization

def expandIndex (m n : ℕ) : ℕ :=
  if n = 0 then 0 else if n ≤ 2 * m then n + 1 else n + 2

def expand (m : ℕ) (S : Set ℕ) : Set ℕ :=
  insert (2 * m + 2) (expandIndex m '' S)

private theorem expandIndex_strict (m : ℕ) : StrictMono (expandIndex m) := by
  intro a b h
  unfold expandIndex
  split_ifs <;> omega

private theorem expandIndex_ne_center (m a : ℕ) : expandIndex m a ≠ 2 * m + 2 := by
  unfold expandIndex
  split_ifs <;> omega

private theorem expand_mem (m a : ℕ) (S : Set ℕ) :
    expandIndex m a ∈ expand m S ↔ a ∈ S := by
  simp [expand, expandIndex_ne_center, (expandIndex_strict m).injective.eq_iff]

private theorem expand_gaps {m : ℕ} {S : Set ℕ} :
    (expand m S)ᶜ = insert 1 (expandIndex m '' Sᶜ) := by
  ext n
  change n ∉ expand m S ↔ n ∈ insert 1 (expandIndex m '' Sᶜ)
  by_cases hn : n = 1
  · subst n
    simp only [Set.mem_insert_iff, true_or, iff_true, expand, not_or]
    refine ⟨by omega, ?_⟩
    rintro ⟨a, _, ha⟩
    unfold expandIndex at ha
    split_ifs at ha <;> omega
  by_cases hc : n = 2 * m + 2
  · subst n
    simp [expand, Set.mem_insert_iff, show 2 * m + 2 ≠ 1 by omega,
      expandIndex_ne_center]
  have hr : ∃ a, expandIndex m a = n := by
    by_cases hz : n = 0
    · exact ⟨0, by simp [expandIndex, hz]⟩
    by_cases hlow : n ≤ 2 * m + 1
    · refine ⟨n - 1, ?_⟩
      simp [expandIndex, show n - 1 ≠ 0 by omega, show n - 1 ≤ 2 * m by omega]
      omega
    · refine ⟨n - 2, ?_⟩
      simp [expandIndex, show n - 2 ≠ 0 by omega, show ¬ n - 2 ≤ 2 * m by omega]
      omega
  obtain ⟨a, rfl⟩ := hr
  simp [expand_mem, hn, (expandIndex_strict m).injective.eq_iff]

private theorem expand_closed {S : Set ℕ} {m F : ℕ}
    (hF : 2 * m < F) (upper : F ≤ 3 * m)
    (minMember : ∀ a ∈ S, 0 < a → m ≤ a)
    (above : ∀ a, F < a → a ∈ S)
    (closed : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S) :
    ∀ a b, a ∈ expand m S → b ∈ expand m S → a + b ∈ expand m S := by
  have tail y (hy : F + 2 < y) : y ∈ expand m S := by
    have he : expandIndex m (y - 2) = y := by
      simp [expandIndex, show y - 2 ≠ 0 by omega, show ¬ y - 2 ≤ 2 * m by omega]
      omega
    rw [← he, expand_mem]
    exact above _ (by omega)
  have center_add y (hy : y ∈ expand m S) : 2 * m + 2 + y ∈ expand m S := by
    rcases hy with hy | ⟨b, hb, rfl⟩
    · change y = 2 * m + 2 at hy
      exact tail _ (by omega)
    by_cases hb0 : b = 0
    · subst b
      simp [expandIndex, expand]
    · have hmb := minMember b hb (by omega)
      apply tail
      unfold expandIndex
      split_ifs <;> omega
  intro a b ha hb
  rcases ha with ha | ⟨x, hx, rfl⟩
  · change a = 2 * m + 2 at ha
    subst a
    exact center_add _ hb
  rcases hb with hb | ⟨y, hy, rfl⟩
  · change b = 2 * m + 2 at hb
    subst b
    rw [add_comm]
    exact center_add _ ((expand_mem _ _ _).2 hx)
  by_cases hx0 : x = 0
  · subst x
    simpa [expandIndex] using (expand_mem m y S).2 hy
  by_cases hy0 : y = 0
  · subst y
    simpa [expandIndex] using (expand_mem m x S).2 hx
  have hmx := minMember x hx (by omega)
  have hmy := minMember y hy (by omega)
  by_cases hxl : x ≤ 2 * m
  · by_cases hyl : y ≤ 2 * m
    · by_cases he : x + y = 2 * m
      · have he' : expandIndex m x + expandIndex m y = 2 * m + 2 := by
          simp [expandIndex, hx0, hy0, hxl, hyl]
          omega
        rw [he']
        exact Set.mem_insert _ _
      · have hsum : expandIndex m x + expandIndex m y = expandIndex m (x + y) := by
          simp [expandIndex, hx0, hy0, hxl, hyl,
            show ¬ x + y ≤ 2 * m by omega]
          omega
        rw [hsum, expand_mem]
        exact closed x y hx hy
    · apply tail
      simp [expandIndex, hx0, hy0, hxl, hyl]
      omega
  · apply tail
    unfold expandIndex
    split_ifs <;> omega

private theorem expand_least {S : Set ℕ} {m : ℕ}
    (least : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m) :
    IsLeast {n : ℕ | 0 < n ∧ n ∈ expand m S} (m + 1) := by
  have hm : 0 < m := least.1.1
  have hindex : expandIndex m m = m + 1 := by
    simp [expandIndex, hm.ne', show m ≤ 2 * m by omega]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [← hindex, expand_mem]
    exact least.1.2
  · rintro n ⟨hn, hnmem⟩
    rcases hnmem with he | ⟨a, ha, rfl⟩
    · change n = 2 * m + 2 at he
      omega
    · have ha0 : 0 < a := by
        by_contra! h
        have he : a = 0 := by omega
        simp [he, expandIndex] at hn
      rw [← hindex]
      exact (expandIndex_strict m).monotone (least.2 ⟨ha0, ha⟩)

private theorem expand_depth {S : Set ℕ} {m g : ℕ} (hg : 3 ≤ g)
    (cutoff : g ≤ 2 * m + 2) :
    {n : ℕ | 0 < n ∧ n ≤ g + 1 - 2 ∧ n ∈ expand m S} =
      expandIndex m '' {n : ℕ | 0 < n ∧ n ≤ g - 2 ∧ n ∈ S} := by
  ext n
  constructor
  · rintro ⟨hn, hcut, hnmem⟩
    rcases hnmem with he | ⟨a, ha, rfl⟩
    · change n = 2 * m + 2 at he
      omega
    · refine ⟨a, ⟨?_, ?_, ha⟩, rfl⟩
      · by_contra! h
        have he : a = 0 := by omega
        simp [he, expandIndex] at hn
      · by_cases ha0 : a = 0
        · omega
        · simp only [expandIndex, ite_eq_right ha0] at hcut
          split_ifs at hcut <;> omega
  · rintro ⟨a, ⟨ha, hcut, haS⟩, rfl⟩
    have he : expandIndex m a = a + 1 := by
      simp [expandIndex, ha.ne', show a ≤ 2 * m by omega]
    refine ⟨by omega, by omega, (expand_mem _ _ _).2 haS⟩

private theorem expand_swap (S : Set ℕ) (m F3 : ℕ) :
    expand m (insert F3 (S \ {m})) =
      insert (expandIndex m F3) (expand m S \ {expandIndex m m}) := by
  ext n
  simp only [expand, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  have hc := (expandIndex_ne_center m m).symm
  have hinj := (expandIndex_strict m).injective
  constructor
  · rintro (rfl | ⟨a, rfl | ⟨ha, hne⟩, rfl⟩)
    · exact Or.inr ⟨Or.inl rfl, hc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨a, ha, rfl⟩, fun h => hne (hinj h)⟩
  · rintro (rfl | ⟨rfl | ⟨a, ha, rfl⟩, hne⟩)
    · exact Or.inr ⟨F3, Or.inl rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, Or.inr ⟨ha, fun h => hne (congrArg _ h)⟩, rfl⟩

private theorem thirdGap_ge_multiplicity {S : AddSubmonoid ℕ} {g m F1 F2 F3 : ℕ}
    (genus : (serradillaGaps S).ncard = g) (hm : m ≤ g - 2) (hg : 3 ≤ g)
    (top : ∀ n, F3 < n → n ∉ S → n = F1 ∨ n = F2) :
    m ≤ F3 := by
  by_contra! h
  have included : serradillaGaps S ⊆ Set.Ioo 0 m ∪ ({F1, F2} : Set ℕ) := by
    intro n hn
    have hnS : n ∉ S := hn
    by_cases hnm : n < m
    · exact Or.inl ⟨Nat.pos_of_ne_zero (fun hzero => hnS (hzero ▸ S.zero_mem)), hnm⟩
    · exact Or.inr (by simpa using top n (by omega) hnS)
  have hFinite : (Set.Ioo 0 m ∪ ({F1, F2} : Set ℕ)).Finite :=
    (Set.finite_Ioo 0 m).union (Set.toFinite _)
  have bound := Set.ncard_le_ncard included hFinite
  have supBound := Set.ncard_union_le (Set.Ioo 0 m) ({F1, F2} : Set ℕ)
  have intervalCard : (Set.Ioo 0 m : Set ℕ).ncard = m - 1 := by
    rw [← Finset.coe_Ioo, Set.ncard_coe_finset, Nat.card_Ioo]
    simp
  have pairBound : ({F1, F2} : Set ℕ).ncard ≤ 2 := by
    simpa using Set.ncard_insert_le F1 ({F2} : Set ℕ)
  rw [genus] at bound
  rw [intervalCard] at supBound
  omega

/-- The two shifts preserve eligibility and depth for the stated range.
    The image has multiplicity m+1 and Frobenius number F1+2. -/
theorem expand_eligible {g r m F1 F2 F3 : ℕ} {S : AddSubmonoid ℕ}
    (hg : 3 ≤ g) (cutoff : g ≤ 2 * m + 2)
    (lower : 2 * m < F1) (upper : F1 ≤ 3 * m)
    (finiteGaps : (serradillaGaps S).Finite) (genus : (serradillaGaps S).ncard = g)
    (depth : (serradillaDepthSet S g).ncard = r)
    (least : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m) (hm : m ≤ g - 2)
    (h32 : F3 < F2) (h21 : F2 < F1) (h1 : F1 ∉ S) (h2 : F2 ∉ S) (h3 : F3 ∉ S)
    (top : ∀ n, F3 < n → n ∉ S → n = F1 ∨ n = F2)
    (swapClosed : ∀ a b, a ∈ insert F3 ((S : Set ℕ) \ {m}) →
      b ∈ insert F3 ((S : Set ℕ) \ {m}) → a + b ∈ insert F3 ((S : Set ℕ) \ {m})) :
    ∃ S' : AddSubmonoid ℕ, (S' : Set ℕ) = expand m (S : Set ℕ) ∧
      serradillaEligible (g + 1) r S' ∧
      IsLeast {n : ℕ | 0 < n ∧ n ∈ S'} (m + 1) ∧
      IsGreatest (serradillaGaps S') (F1 + 2) := by
  have hm0 : 0 < m := least.1.1
  have minMember (a : ℕ) (ha : a ∈ (S : Set ℕ)) (ha0 : 0 < a) : m ≤ a :=
    least.2 ⟨ha0, ha⟩
  have above a (ha : F1 < a) : a ∈ (S : Set ℕ) := by
    by_contra hn
    rcases top a (by omega) hn with rfl | rfl <;> omega
  have minThird : m ≤ F3 := thirdGap_ge_multiplicity genus hm hg top
  let S' : AddSubmonoid ℕ :=
    { carrier := expand m (S : Set ℕ)
      zero_mem' := by simpa [expandIndex] using (expand_mem m 0 (S : Set ℕ)).2 S.zero_mem
      add_mem' := fun {a b} ha hb =>
        expand_closed lower upper minMember above (fun _ _ ha hb => S.add_mem ha hb) a b ha hb }
  have newLeast : IsLeast {n : ℕ | 0 < n ∧ n ∈ S'} (m + 1) := expand_least least
  have idxM : expandIndex m m = m + 1 := by
    simp [expandIndex, hm0.ne', show m ≤ 2 * m by omega]
  have idxF : expandIndex m F1 = F1 + 2 := by
    simp [expandIndex, show F1 ≠ 0 by omega, not_le.mpr lower]
  have indexStrict := expandIndex_strict m
  have newTop (n : ℕ) (hn : expandIndex m F3 < n) (hGap : n ∉ S') :
      n = expandIndex m F1 ∨ n = expandIndex m F2 := by
    change n ∈ (expand m (S : Set ℕ))ᶜ at hGap
    rw [expand_gaps] at hGap
    rcases hGap with he | ⟨a, ha, rfl⟩
    · change n = 1 at he
      have h3m : expandIndex m m ≤ expandIndex m F3 := indexStrict.monotone minThird
      omega
    · rcases top a (indexStrict.lt_iff_lt.mp hn) ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have newGap (n : ℕ) (hn : n ∉ S) : expandIndex m n ∉ S' :=
    fun h => hn ((expand_mem m n (S : Set ℕ)).1 h)
  have largest : IsGreatest (serradillaGaps S') (F1 + 2) := by
    rw [← idxF]
    refine ⟨newGap F1 h1, ?_⟩
    intro n hn
    by_cases h : expandIndex m F3 < n
    · rcases newTop n h hn with rfl | rfl
      · exact le_rfl
      · exact indexStrict.monotone h21.le
    · exact (not_lt.mp h).trans (indexStrict.monotone (h32.trans h21).le)
  refine ⟨S', rfl, ?_, newLeast, largest⟩
  refine ⟨⟨?_, ?_⟩, ?_, m+1, expandIndex m F1, expandIndex m F2, expandIndex m F3,
    newLeast, by omega, ⟨indexStrict h32, indexStrict h21, newGap F1 h1,
      newGap F2 h2, newGap F3 h3, newTop⟩, ?_⟩
  · change ((expand m (S : Set ℕ))ᶜ).Finite
    rw [expand_gaps]
    exact (finiteGaps.image _).insert _
  · change ((expand m (S : Set ℕ))ᶜ).ncard = g + 1
    rw [expand_gaps]
    change (insert 1 (expandIndex m '' serradillaGaps S)).ncard = g + 1
    rw [Set.ncard_insert_of_notMem (hs := finiteGaps.image _),
      Set.ncard_image_of_injective _ indexStrict.injective]
    · exact congrArg (· + 1) genus
    · rintro ⟨a, _, ha⟩
      unfold expandIndex at ha
      split_ifs at ha <;> omega
  · change {n : ℕ | 0 < n ∧ n ≤ g + 1 - 2 ∧ n ∈ expand m (S : Set ℕ)}.ncard = r
    rw [expand_depth hg cutoff, Set.ncard_image_of_injective _ indexStrict.injective]
    exact depth
  · let T : Set ℕ := insert F3 ((S : Set ℕ) \ {m})
    have minT a (ha : a ∈ T) (ha0 : 0 < a) : m ≤ a := by
      rcases ha with he | ⟨ha, _⟩
      · change a = F3 at he
        simpa [he] using minThird
      · exact minMember a ha ha0
    have aboveT a (ha : F1 < a) : a ∈ T :=
      Or.inr ⟨above a ha, fun he => by
        change a = m at he
        omega⟩
    have eq : expand m T =
        insert (expandIndex m F3) (expand m (S : Set ℕ) \ {m+1}) := by
      rw [← idxM]
      exact expand_swap (S : Set ℕ) m F3
    let U := insert (expandIndex m F3) (expand m (S : Set ℕ) \ {m + 1})
    change ∀ a b, a ∈ U → b ∈ U → a + b ∈ U
    have hU : U = expand m T := eq.symm
    rw [hU]
    exact expand_closed lower upper minT aboveT swapClosed

theorem expand_injective {S T : Set ℕ} {m k : ℕ}
    (leastS : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m)
    (leastT : IsLeast {n : ℕ | 0 < n ∧ n ∈ T} k)
    (same : expand m S = expand k T) : S = T := by
  have hS := expand_least leastS
  have hT := expand_least leastT
  rw [← same] at hT
  obtain rfl : m = k := Nat.succ.inj (hS.unique hT)
  ext n
  rw [← expand_mem m n S, same, expand_mem]

end TriOrdinarization

#print axioms TriOrdinarization.expand_eligible
#print axioms TriOrdinarization.expand_injective
