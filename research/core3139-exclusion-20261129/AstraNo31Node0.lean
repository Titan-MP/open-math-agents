import AstraNo31Frontier

namespace Core3139AstraNo31

set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
theorem first_checked : branches blocked {43,47} 80 17 stock17 after17 = true := by decide +kernel

end Core3139AstraNo31
