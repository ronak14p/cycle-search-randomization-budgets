import Mathlib.Tactic

namespace Sweep

variable {V : Type} {E : V → V → ℤ → Prop}

/-- A walk annotated with its total weight, allowing parallel edges. -/
inductive Route (E : V → V → ℤ → Prop) : V → V → ℤ → Prop
  | nil (u) : Route E u u 0
  | step {u v t a b} : Route E u v a → E v t b → Route E u t (a+b)

theorem join {u v t : V} {a b : ℤ} (h : Route E u v a) (g : Route E v t b) :
    Route E u t (a+b) := by
  induction g with
  | nil => simpa using h
  | step _ e ih => rw [← add_assoc]; exact .step ih e

theorem telescoping (P : V → ℤ) (h : ∀ u v b, E u v b → P u + b ≤ P v)
    {u v : V} {a : ℤ} (g : Route E u v a) : P u + a ≤ P v := by
  induction g with
  | nil => simp
  | step _ e ih => linarith [h _ _ _ e]

theorem tickets (r : V) (conn : ∀ u v, ∃ a, Route E u v a) :
    (∃ P : V → ℤ, ∀ u v b, E u v b → P u + b ≤ P v) ↔
    ∀ a, Route E r r a → a ≤ 0 := by
  constructor
  · rintro ⟨P,h⟩ a g
    linarith [telescoping P h g]
  · intro h
    have mx (v : V) : ∃ z, Route E r v z ∧ ∀ a, Route E r v a → a ≤ z := by
      obtain ⟨b,g⟩ := conn v r
      apply Int.exists_greatest_of_bdd _ (conn r v)
      exact ⟨-b, fun a f => by linarith [h _ (join f g)]⟩
    choose P hp hmax using mx
    exact ⟨P, fun u v b e => hmax v _ (.step (hp u) e)⟩

variable {I : Type}

def load (s : Finset I) (b : I → ℚ) (m : ℤ) (d : ℚ) : ℤ :=
  ∑ i ∈ s, ⌈(m-d)*b i⌉

theorem slack (s : Finset I) (b : I → ℚ) (m w : ℤ) (d : ℚ)
    (h : (m-d) * (∑ i ∈ s, b i) + s.card ≤ ((m*w : ℤ) : ℚ)) :
    load s b m d ≤ m*w := by
  have g : (↑(load s b m d) : ℚ) ≤ ∑ i ∈ s, ((m-d)*b i + 1) := by
    unfold load
    push_cast
    exact Finset.sum_le_sum fun i _ => (Int.ceil_lt_add_one _).le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at g
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at g
  exact_mod_cast g.trans h

theorem critical (s : Finset I) (b : I → ℚ) (m w : ℤ)
    (h : ∑ i ∈ s, b i = (w : ℚ)) :
    load s b m 0 ≤ m*w ↔ ∀ i ∈ s, ∃ z : ℤ, (m : ℚ)*b i = z := by
  have eq : ∑ i ∈ s, (m : ℚ)*b i = ↑(m*w) := by
    rw [← Finset.mul_sum,h]; push_cast; rfl
  have cast : (↑(load s b m 0) : ℚ) = ∑ i ∈ s, (↑⌈(m : ℚ)*b i⌉ : ℚ) := by
    simp [load]
  constructor
  · intro hl i hi
    have le : (↑(load s b m 0) : ℚ) ≤ ↑(m*w) := by exact_mod_cast hl
    rw [cast,← eq] at le
    refine ⟨⌈(m : ℚ)*b i⌉, le_antisymm (Int.le_ceil _) ?_⟩
    by_contra! bad
    exact (not_lt.mpr le) (Finset.sum_lt_sum (fun j _ => Int.le_ceil _) ⟨i,hi,bad⟩)
  · intro hi
    have g : (↑(load s b m 0) : ℚ) = ↑(m*w) := by
      rw [cast,← eq]
      apply Finset.sum_congr rfl
      intro i gi
      obtain ⟨z,hz⟩ := hi i gi
      rw [hz,Int.ceil_intCast]
    exact_mod_cast g.le

theorem period (s : Finset I) (b : I → ℚ) (m w D : ℤ) (d : ℚ)
    (h : ∑ i ∈ s, b i = (w : ℚ))
    (hd : ∀ i ∈ s, ∃ z : ℤ, (D : ℚ)*b i = z) :
    load s b (m+D) d ≤ (m+D)*w ↔ load s b m d ≤ m*w := by
  have eq : load s b (m+D) d = load s b m d + load s b D 0 := by
    unfold load
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨z,hz⟩ := hd i hi
    rw [Int.cast_add, show ((m : ℚ)+D-d)*b i = (m-d)*b i + D*b i by ring,
      sub_zero,hz,Int.ceil_intCast,Int.ceil_add_intCast]
  have h1 := (critical s b D w h).mpr hd
  have h2 : (↑(D*w) : ℚ) ≤ ↑(load s b D 0) := by
    unfold load
    push_cast
    rw [← h, Finset.mul_sum]
    simp only [sub_zero]
    exact Finset.sum_le_sum fun _ _ => Int.le_ceil _
  have h3 : D*w ≤ load s b D 0 := by exact_mod_cast h2
  rw [eq,le_antisymm h1 h3,add_mul,add_le_add_iff_right]

/-- Counts of omissions at the three vertices. -/
def Triangle (a b u v m : ℤ) : Prop :=
  ∃ x y z : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z=m ∧
    m ≤ m-z ∧ (b-v)*m ≤ b*(m-x) ∧ u*m ≤ a*(m-y)

theorem realization (a b u v m : ℤ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ua : u ≤ a) (vb : v ≤ b)
    (det : a*v-b*u=1) :
    Triangle a b u v m ↔ ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ m=a*i+b*j := by
  constructor
  · rintro ⟨x,y,z,_,_,hz,hs,h0,h1,h2⟩
    have he : m-y=x := by omega
    rw [he] at h2
    refine ⟨v*m-b*x,a*x-u*m,by linarith,by linarith,?_⟩
    linear_combination -m * det
  · rintro ⟨i,j,hi,hj,rfl⟩
    refine ⟨u*i+v*j,(a-u)*i+(b-v)*j,0,by positivity,
      add_nonneg (mul_nonneg (by omega) hi) (mul_nonneg (by omega) hj),
      le_rfl,by ring,by omega,?_,?_⟩
    · have e : b*((a*i+b*j)-(u*i+v*j))-(b-v)*(a*i+b*j) = i := by
        linear_combination i * det
      linarith
    · have e : a*((a*i+b*j)-((a-u)*i+(b-v)*j))-u*(a*i+b*j) = j := by
        linear_combination j * det
      linarith

end Sweep

namespace Sweep
variable {I C : Type}

def passes (s : C → Finset I) (w : C → ℤ) (b : I → ℚ) (m : ℤ) (d : ℚ) :=
  ∀ c, load (s c) b m d ≤ m*w c

theorem reduction (s : C → Finset I) (w : C → ℤ) (b : I → ℚ) (m : ℤ)
    (h : ∀ c, ∑ i ∈ s c, b i ≠ (w c : ℚ) →
      (m : ℚ) * (∑ i ∈ s c, b i) + (s c).card ≤ ↑(m*w c))
    (d : ℚ) (hd : 0 ≤ d) (hb : ∀ i, 0 ≤ b i) :
    passes s w b m d ↔
      ∀ c, ∑ i ∈ s c, b i = (w c : ℚ) → load (s c) b m d ≤ m*w c := by
  refine ⟨fun g c _ => g c, ?_⟩
  intro g c
  by_cases e : ∑ i ∈ s c, b i = (w c : ℚ)
  · exact g c e
  apply slack
  apply le_trans _ (h c e)
  gcongr
  · exact Finset.sum_nonneg fun i _ => hb i
  · linarith

theorem spectrum (s : C → Finset I) (w : C → ℤ) (b : I → ℚ) (m : ℤ)
    (h : ∀ c, ∑ i ∈ s c, b i ≠ (w c : ℚ) →
      (m : ℚ) * (∑ i ∈ s c, b i) + (s c).card ≤ ↑(m*w c))
    (hb : ∀ i, 0 ≤ b i) :
    passes s w b m 0 ↔
    ∀ c, ∑ i ∈ s c, b i = (w c : ℚ) →
      ∀ i ∈ s c, ∃ z : ℤ, (m : ℚ)*b i = z := by
  rw [reduction s w b m h 0 le_rfl hb]
  exact forall_congr' fun c => forall_congr' fun e => critical _ _ _ _ e

theorem repeatLoss (s : C → Finset I) (w : C → ℤ) (b : I → ℚ) (m D : ℤ)
    (h : ∀ t : ℤ, m ≤ t → ∀ c, ∑ i ∈ s c, b i ≠ (w c : ℚ) →
      (t : ℚ) * (∑ i ∈ s c, b i) + (s c).card ≤ ↑(t*w c))
    (hb : ∀ i, 0 ≤ b i) (d : ℚ) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hper : ∀ c, ∑ i ∈ s c, b i = (w c : ℚ) →
      ∀ i ∈ s c, ∃ z : ℤ, (D : ℚ)*b i = z) :
    passes s w b (m+D) d ↔ passes s w b m d := by
  rw [reduction s w b m (h m le_rfl) d hd hb,
      reduction s w b (m+D) (h _ (by omega)) d hd hb]
  exact forall_congr' fun c => forall_congr' fun e => period _ _ _ _ _ _ e (hper c e)

end Sweep
#print axioms Sweep.tickets
#print axioms Sweep.slack
#print axioms Sweep.critical
#print axioms Sweep.period
#print axioms Sweep.reduction
#print axioms Sweep.spectrum
#print axioms Sweep.repeatLoss
#print axioms Sweep.realization

namespace Sweep

theorem sharpBound {I : Type} (s : Finset I) (b : I → ℚ) (m w : ℤ) (d ε : ℚ)
    (hs : s.Nonempty) (small : (s.card : ℚ)*ε ≤ 1)
    (base : (m : ℚ)*(∑ i ∈ s, b i) ≤ ↑(m*w))
    (loss : ∀ i ∈ s, 1-ε ≤ d*b i) :
    load s b m d ≤ m*w := by
  have g : (↑(load s b m d) : ℚ) < ∑ i ∈ s, ((m : ℚ)*b i + ε) := by
    unfold load
    push_cast
    apply Finset.sum_lt_sum_of_nonempty hs
    intro i hi
    linarith [Int.ceil_lt_add_one (((m : ℚ)-d)*b i), loss i hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at g
  have f : (↑(load s b m d) : ℚ) < ↑(m*w) + 1 := by linarith
  have g' : load s b m d < m*w+1 := by exact_mod_cast f
  omega

end Sweep
#print axioms Sweep.sharpBound
