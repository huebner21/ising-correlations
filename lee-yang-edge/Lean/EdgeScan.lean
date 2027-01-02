import EdgeForest
open Real Set Filter Topology
noncomputable section
namespace Edge.Scan

/- Scan an ordered edge list. A state may carry the current partition and
the accepted edges. An idempotent edge (merge e s = s) is optional. -/
variable {E S : Type*}

def raw (join : E → S → S) (off on : E → ℝ) (pay : S → ℝ) : List E → S → ℝ
  | [], s => pay s
  | e::es, s => off e * raw join off on pay es s +
    on e * raw join off on pay es (join e s)

def grouped [DecidableEq S] (join : E → S → S) (off on : E → ℝ)
    (pay : S → ℝ) : List E → S → ℝ
  | [], s => pay s
  | e::es, s => if join e s = s then
      (off e + on e) * grouped join off on pay es s else
      off e * grouped join off on pay es s +
        on e * grouped join off on pay es (join e s)

theorem grouping [DecidableEq S] (join : E → S → S) (off on : E → ℝ)
    (pay : S → ℝ) (es : List E) (s : S) :
    raw join off on pay es s = grouped join off on pay es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [raw, grouped, ih, ih]
    split
    · rename_i h; rw [h, add_mul]
    · rfl

/-- Count accepted edges only, along any fixed inclusion pattern. -/
def accepted [DecidableEq S] (join : E → S → S) : List E → S → ℕ
  | [], _ => 0
  | e::es, s => (if join e s = s then 0 else 1) + accepted join es (join e s)

theorem accounting [DecidableEq S] (join : E → S → S) (components : S → ℕ)
    (drop : ∀ e s, join e s ≠ s → components (join e s) + 1 = components s)
    (es : List E) (s : S) :
    accepted join es s + components (es.foldl (fun u e => join e u) s) =
      components s := by
  induction es generalizing s with
  | nil => simp [accepted]
  | cons e es ih =>
    rw [accepted,List.foldl_cons]
    have h := ih (join e s)
    split
    · rename_i eq; rw [zero_add,h,eq]
    · rename_i ne; have d := drop e s ne; omega

theorem equality_pass (t : ℝ) (w : ℕ) (same : Bool) :
    t^w + (1-t^w)*(if same then 1 else 0) = (if same then 1 else t^w) := by
  cases same <;> simp

/-- A character average over independent free signs. The parity list
contains the number of occurrences at each contracted component. -/
def signs : List ℕ → ℝ
  | [] => 1
  | a::as => (signs as + (-1:ℝ)^a * signs as)/2

theorem signs_eval (l : List ℕ) : signs l = if ∀ a ∈ l, Even a then 1 else 0 := by
  classical
  induction l with
  | nil => simp [signs]
  | cons a as ih =>
    rw [signs,ih]
    rcases Nat.even_or_odd a with ha|ha
    · rw [ha.neg_one_pow]; simp [ha]
    · rw [ha.neg_one_pow]
      simp [Nat.not_even_iff_odd.mpr ha]
      split <;> norm_num

theorem contracted_mass (k c : ℕ) (l : List ℕ) :
    (2:ℝ)^c * signs l / 2^k =
    if ∀ a ∈ l, Even a then (2:ℝ)^c/2^k else 0 := by
  classical
  rw [signs_eval]
  split <;> simp

theorem first_pass (K : ℝ) (same : Bool) :
    let t := exp (-2*K)
    let p := 1-t
    let τ : ℝ := if same then 1 else -1
    let b : ℕ := if same then 0 else 1
    t * (exp (2*K*τ)-1) = p * τ * t^b ∧
    t + t*(exp (2*K*τ)-1) = t^(2*b) := by
  dsimp only
  cases same
  · simp only [Bool.false_eq_true, if_false, mul_neg_one, pow_one]
    rw [neg_mul]
    constructor <;> ring
  · simp only [if_true, mul_one, pow_zero, mul_zero]
    have eq : exp (-2*K) * exp (2*K) = 1 := by rw [← exp_add]; ring_nf; simp
    constructor <;> linarith
end Edge.Scan
