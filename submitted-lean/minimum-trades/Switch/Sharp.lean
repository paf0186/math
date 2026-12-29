module

public import Switch.Separate

/-! The gap above the minimum distance is attained at order twelve. -/
@[expose] public section
open Matrix Finset
namespace Switch.Twenty

def first12 := unpack 12
  #[1142, 4095, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477]

def second12 := unpack 12
  #[6, 2959, 1811, 3621, 3147, 2193, 297, 605, 1215, 2423, 739, 1477]

theorem sharp : first12.IsHadamard /\ second12.IsHadamard /\ dist first12 second12 = 16 := by
  refine And.intro (had_of_dot (unpack_sign _ _) ?_)
    (And.intro (had_of_dot (unpack_sign _ _) ?_) ?_) <;> decide +kernel

end Switch.Twenty
