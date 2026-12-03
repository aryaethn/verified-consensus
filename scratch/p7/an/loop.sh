#!/bin/bash
# P7 scratch compile loop: build the target modules, delete every declaration with an error, repeat.
cd /srv/work/fradamt/decoupled-consensus/eth-consensus-lean/epbs-m4-p7spike
T=$(tr '\n' ' ' < .amp/in/targets.txt)
for it in $(seq 1 300); do
  lake build $T > .amp/in/build-$it.log 2>&1
  rc=$?
  n=$(grep -c "error: " .amp/in/build-$it.log)
  echo "iteration $it rc=$rc errors=$n $(date -u +%T)"
  if [ $rc -eq 0 ]; then echo DONE; break; fi
  if [ $n -eq 0 ]; then echo "failed without located errors"; tail -20 .amp/in/build-$it.log; break; fi
  (cd .amp/in/an && python3 p7edit.py iterate ../build-$it.log) || break
done
